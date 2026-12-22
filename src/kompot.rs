//! Kompot (`docs/kompot.md`, version 1, file major 0): what one kernel
//! build learned while it checked one Susz file. This module reads and
//! writes BINDING, PRODUCER, OUTCOMES and TRACES (sections 1-6 of the
//! spec), and hashes the Susz file BINDING names.
//!
//! The framing (header, trailer, directory) is Susz's (spec section 4) with
//! Kompot's magics, major and counts, checked by the same code as Susz's.

use crate::format::{get_varint, put_varint, VarintError, ENTRY_LEN, MUST_UNDERSTAND};
use crate::read::{self, Class, Decl, Event, File, Framing, Section};
use std::fmt;
use std::io;

/// File magic, `"KOMP\r\n\x1a\n"`.
pub const MAGIC: [u8; 8] = *b"KOMP\r\n\x1a\n";
/// End magic: the magic's first four bytes backwards, as Susz's.
pub const END_MAGIC: [u8; 4] = *b"PMOK";
/// The major version this module reads and writes.
pub const MAJOR: u16 = 0;

pub const SEC_BINDING: u16 = 1;
pub const SEC_PRODUCER: u16 = 2;
pub const SEC_OUTCOMES: u16 = 3;
pub const SEC_TRACES: u16 = 4;
/// An older carry must decline even when neither Susz file has a true let.
pub const SEC_INDUCTIVE_NAMES: u16 = 5;

/// The flags a known section id must carry, `None` for an unknown id.
/// Every known section is must-understand; ids 6 and up are reserved and
/// read as unknown Susz sections are (skipped, or declined when flagged).
pub fn known_flags(id: u16) -> Option<u16> {
    match id {
        SEC_BINDING | SEC_PRODUCER | SEC_OUTCOMES | SEC_TRACES | SEC_INDUCTIVE_NAMES => {
            Some(MUST_UNDERSTAND)
        }
        _ => None,
    }
}

/// A section's name for messages.
pub fn section_name(id: u16) -> String {
    match id {
        SEC_BINDING => "BINDING".into(),
        SEC_PRODUCER => "PRODUCER".into(),
        SEC_OUTCOMES => "OUTCOMES".into(),
        SEC_TRACES => "TRACES".into(),
        SEC_INDUCTIVE_NAMES => "INDUCTIVE_NAMES".into(),
        n => format!("section {n}"),
    }
}

const FRAMING: Framing = Framing {
    kind: "Kompot",
    magic: MAGIC,
    end_magic: END_MAGIC,
    major: MAJOR,
    known_flags,
    name: section_name,
    required: &[SEC_BINDING, SEC_PRODUCER, SEC_OUTCOMES, SEC_TRACES],
};

pub type Hash = [u8; 32];

/// SHA-256 of some bytes: BINDING's `susz-sha256` is that of the Susz
/// file, PRODUCER's `build` that of the kernel's executable.
pub fn sha256(bytes: &[u8]) -> Hash {
    use sha2::{Digest, Sha256};
    Sha256::digest(bytes).into()
}

/// SHA-256 of everything `r` yields, a buffer at a time, so a 35 GB Susz
/// file is hashed without holding it.
pub fn sha256_reader(mut r: impl io::Read) -> io::Result<Hash> {
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    let mut buf = vec![0u8; 1 << 20];
    loop {
        match r.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => h.update(&buf[..n]),
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) => return Err(e),
        }
    }
    Ok(h.finalize().into())
}

/// SHA-256 of a file's bytes, read a buffer at a time: BINDING's
/// `susz-sha256` of a Susz file, PRODUCER's `build` of an executable.
pub fn sha256_file(path: impl AsRef<std::path::Path>) -> io::Result<Hash> {
    sha256_reader(std::fs::File::open(path)?)
}

/// A file a Kompot file is bound to, pinned for one run (rule 1): the Susz
/// file a kernel checks or `carry` reads, or a kernel's own executable
/// (PRODUCER's `build`). [`Pin::open`] takes the file's identity and
/// times, then its SHA-256, before the run uses it; [`Pin::verify`] at the
/// end takes them again, from the open file and from the path, and hashes
/// the file again. A run whose files changed in between writes nothing and
/// fails: the bytes it checked may not be the bytes the hash names.
///
/// What it catches: a write in place (the bytes or the times change, which a
/// write through a shared mapping does too), a truncation, a file replaced
/// under the path by a rename and put back (a rename sets the file's
/// change time). What it leaves: a write that restores the very bytes it
/// changed before [`Pin::verify`] and that the system does not stamp with a
/// new modification time (a shared mapping whose page the system never
/// marks); and anything that sets the change time back, which takes the
/// system clock.
pub struct Pin {
    path: std::path::PathBuf,
    file: std::fs::File,
    stamp: Stamp,
    /// The SHA-256 of the file's bytes when it was pinned.
    pub sha256: Hash,
}

/// A file's identity, length and times, as `stat` gives them.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Stamp {
    dev: u64,
    ino: u64,
    len: u64,
    mtime: (i64, i64),
    ctime: (i64, i64),
}

impl Stamp {
    #[cfg(unix)]
    fn of(m: &std::fs::Metadata) -> Stamp {
        use std::os::unix::fs::MetadataExt;
        Stamp {
            dev: m.dev(),
            ino: m.ino(),
            len: m.len(),
            mtime: (m.mtime(), m.mtime_nsec()),
            ctime: (m.ctime(), m.ctime_nsec()),
        }
    }
    #[cfg(not(unix))]
    fn of(m: &std::fs::Metadata) -> Stamp {
        let t = |x: io::Result<std::time::SystemTime>| {
            x.ok()
                .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                .map_or((0, 0), |d| (d.as_secs() as i64, d.subsec_nanos() as i64))
        };
        Stamp {
            dev: 0,
            ino: 0,
            len: m.len(),
            mtime: t(m.modified()),
            ctime: t(m.created()),
        }
    }
}

/// SHA-256 of an open file's bytes, read at offsets (the file's position
/// is not used).
fn sha256_of_file(f: &std::fs::File, len: u64) -> io::Result<Hash> {
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    let mut buf = vec![0u8; 1 << 20];
    let mut at = 0u64;
    loop {
        let n = read_at(f, &mut buf, at)?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
        at += n as u64;
    }
    if at != len {
        return Err(io::Error::other(format!(
            "{at} bytes read, the file had {len}"
        )));
    }
    Ok(h.finalize().into())
}

#[cfg(unix)]
fn read_at(f: &std::fs::File, buf: &mut [u8], at: u64) -> io::Result<usize> {
    use std::os::unix::fs::FileExt;
    loop {
        match f.read_at(buf, at) {
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            r => return r,
        }
    }
}

#[cfg(windows)]
fn read_at(f: &std::fs::File, buf: &mut [u8], at: u64) -> io::Result<usize> {
    std::os::windows::fs::FileExt::seek_read(f, buf, at)
}

impl Pin {
    /// Pins the file at `path`: opens it, takes its stamp, hashes it, and
    /// takes the stamp again (a file that changes while it is hashed is
    /// refused here already).
    pub fn open(path: impl AsRef<std::path::Path>) -> io::Result<Pin> {
        let path = path.as_ref().to_path_buf();
        let file = std::fs::File::open(&path)?;
        let stamp = Stamp::of(&file.metadata()?);
        let sha256 = sha256_of_file(&file, stamp.len)?;
        if Stamp::of(&file.metadata()?) != stamp {
            return Err(io::Error::other("the file changed while it was hashed"));
        }
        Ok(Pin {
            path,
            file,
            stamp,
            sha256,
        })
    }

    /// The pinned file, open: map or read this one, not the path again,
    /// which may name another file by now.
    pub fn file(&self) -> &std::fs::File {
        &self.file
    }

    /// The path the file was pinned at.
    pub fn path(&self) -> &std::path::Path {
        &self.path
    }

    /// A path that names the pinned file itself, not whatever the pinned
    /// path names now: `/dev/fd/N` (macOS, the BSDs; opening it is a `dup`
    /// of the pinned descriptor) or `/proc/self/fd/N` (Linux; opening it
    /// opens the pinned inode again), N the descriptor this pin holds open.
    /// For a reader that can only open paths (Pestka's runtime opens a
    /// path on each thread): it reads the very file pinned for as long as
    /// the pin lives, whatever happens to the path or its directories.
    /// Checked before it is given: opened, it must be the pinned file
    /// (device and inode), else an error. Read it at offsets (`pread`):
    /// on macOS every open of it shares the pinned descriptor's offset.
    #[cfg(unix)]
    pub fn fd_path(&self) -> io::Result<String> {
        use std::os::unix::io::AsRawFd;
        let fd = self.file.as_raw_fd();
        let p = if cfg!(target_os = "linux") {
            format!("/proc/self/fd/{fd}")
        } else {
            format!("/dev/fd/{fd}")
        };
        let m = std::fs::File::open(&p)?.metadata()?;
        let s = Stamp::of(&m);
        if (s.dev, s.ino, s.len) != (self.stamp.dev, self.stamp.ino, self.stamp.len) {
            return Err(io::Error::other(format!(
                "{p} does not open the pinned file {}",
                self.path.display()
            )));
        }
        Ok(p)
    }

    /// The pinned file mapped (read into memory when it cannot be mapped),
    /// as [`crate::open_mmap`] maps a path.
    ///
    /// # Safety
    ///
    /// As [`crate::open_mmap`]: a change to the file shows through the
    /// mapping. [`Pin::verify`] at the end of the run is what catches it.
    #[cfg(feature = "mmap")]
    pub unsafe fn map(&self) -> io::Result<crate::Mapped> {
        // SAFETY: the caller's promise above.
        unsafe { crate::mmap::map_file(&self.file) }
    }

    /// Whether the file is still the one pinned, with the same bytes: its
    /// stamp, through the open file and through the path, and its SHA-256.
    /// A message saying what changed when it is not.
    pub fn verify(&self) -> Result<(), String> {
        let what = self.path.display();
        let held = self
            .file
            .metadata()
            .map_err(|e| format!("{what}: cannot stat it again: {e}"))?;
        if Stamp::of(&held) != self.stamp {
            return Err(format!("{what} was changed during the run"));
        }
        let now = std::fs::metadata(&self.path)
            .map_err(|e| format!("{what}: cannot stat it again: {e}"))?;
        if Stamp::of(&now) != self.stamp {
            return Err(format!("{what} was replaced during the run"));
        }
        let h = sha256_of_file(&self.file, self.stamp.len)
            .map_err(|e| format!("{what}: cannot hash it again: {e}"))?;
        if h != self.sha256 {
            return Err(format!("{what} was changed during the run (SHA-256)"));
        }
        Ok(())
    }
}

/// The executable of this process, pinned (PRODUCER's `build`). A kernel
/// pins it when it starts, before it checks anything, and verifies it
/// before it writes a Kompot file or reports a result that used one.
///
/// The file pinned is the image the process runs, not whatever its path
/// names by the time it is pinned (a file put there between `exec` and
/// the pin would otherwise be hashed in place of the one running). Linux:
/// `/proc/self/exe`, which opens the running image whatever its path names
/// now. macOS: the path of the executable, pinned, and then its device and
/// inode must be those of the file the system mapped this code from
/// (`proc_pidinfo` of the region holding this crate's code), else an
/// error. Elsewhere: the path [`std::env::current_exe`] gives, with that
/// window left open.
pub fn pin_executable() -> io::Result<Pin> {
    #[cfg(target_os = "linux")]
    {
        Pin::open("/proc/self/exe")
    }
    #[cfg(target_os = "macos")]
    {
        pin_image(std::env::current_exe()?)
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        Pin::open(std::env::current_exe()?)
    }
}

/// The file at `path` pinned when it is the one this process's code was
/// mapped from (device and inode), else an error (macOS).
#[cfg(target_os = "macos")]
fn pin_image(path: impl AsRef<std::path::Path>) -> io::Result<Pin> {
    let pin = Pin::open(path)?;
    let (dev, ino) = image::running()?;
    if pin.stamp.dev as u32 != dev || pin.stamp.ino != ino {
        return Err(io::Error::other(format!(
            "{} is not the file this process runs (it was replaced after it was started)",
            pin.path.display()
        )));
    }
    Ok(pin)
}

/// The file this process's code was mapped from, by `proc_pidinfo`
/// (`PROC_PIDREGIONPATHINFO`, sys/proc_info.h): the vnode behind the
/// region that holds [`image::running`] itself, which is linked into the
/// executable (this crate is never a dynamic library of its own).
#[cfg(target_os = "macos")]
mod image {
    use std::io;

    /// struct proc_regioninfo
    #[allow(dead_code)]
    #[repr(C)]
    struct RegionInfo {
        protection: u32,
        max_protection: u32,
        inheritance: u32,
        flags: u32,
        offset: u64,
        behavior: u32,
        user_wired_count: u32,
        user_tag: u32,
        pages_resident: u32,
        pages_shared_now_private: u32,
        pages_swapped_out: u32,
        pages_dirtied: u32,
        ref_count: u32,
        shadow_depth: u32,
        share_mode: u32,
        private_pages_resident: u32,
        shared_pages_resident: u32,
        obj_id: u32,
        depth: u32,
        address: u64,
        size: u64,
    }

    /// struct vinfo_stat
    #[allow(dead_code)]
    #[repr(C)]
    struct VinfoStat {
        dev: u32,
        mode: u16,
        nlink: u16,
        ino: u64,
        uid: u32,
        gid: u32,
        times: [i64; 8],
        size: i64,
        blocks: i64,
        blksize: i32,
        flags: u32,
        gen: u32,
        rdev: u32,
        qspare: [i64; 2],
    }

    /// struct proc_regionwithpathinfo: proc_regioninfo, then
    /// vnode_info_path (vnode_info: vinfo_stat, vi_type, vi_pad, vi_fsid;
    /// then MAXPATHLEN bytes of path).
    #[allow(dead_code)]
    #[repr(C)]
    struct RegionWithPath {
        region: RegionInfo,
        stat: VinfoStat,
        vtype: i32,
        pad: i32,
        fsid: [i32; 2],
        path: [u8; 1024],
    }

    const PROC_PIDREGIONPATHINFO: i32 = 8;

    extern "C" {
        fn proc_pidinfo(pid: i32, flavor: i32, arg: u64, buffer: *mut u8, size: i32) -> i32;
    }

    /// Device and inode of the file the region holding this function was
    /// mapped from.
    pub fn running() -> io::Result<(u32, u64)> {
        const _: () = assert!(std::mem::size_of::<RegionWithPath>() == 1272);
        let at = running as fn() -> io::Result<(u32, u64)> as usize as u64;
        let mut info = std::mem::MaybeUninit::<RegionWithPath>::zeroed();
        let size = std::mem::size_of::<RegionWithPath>() as i32;
        // SAFETY: the buffer is `size` bytes, as the call is told.
        let n = unsafe {
            proc_pidinfo(
                std::process::id() as i32,
                PROC_PIDREGIONPATHINFO,
                at,
                info.as_mut_ptr().cast(),
                size,
            )
        };
        if n != size {
            return Err(io::Error::other(format!(
                "cannot find the file this process runs (proc_pidinfo: {n}, {})",
                io::Error::last_os_error()
            )));
        }
        // SAFETY: zeroed, then filled whole by the call.
        let info = unsafe { info.assume_init() };
        let r = &info.region;
        if !(r.address <= at && at - r.address < r.size) || info.stat.ino == 0 {
            return Err(io::Error::other(
                "cannot find the file this process runs (no file behind its code)",
            ));
        }
        Ok((info.stat.dev, info.stat.ino))
    }
}

/// Which Susz file (section 3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Binding {
    /// SHA-256 of the bound Susz file's bytes.
    pub susz_sha256: Hash,
    /// SHA-256 of the Susz file a `carry` started from; zeros for a file a
    /// check wrote.
    pub carried_from: Hash,
}

/// A name component, by value, as in Susz name records.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Component {
    Str(String),
    Num(u64),
}

/// A name, root first.
pub type Name = Vec<Component>;

/// A name of string components, root first: `name(&["Nat", "succ"])`.
pub fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .map(|s| Component::Str(s.to_string()))
        .collect()
}

/// The dotted form of a name, as `verify` prints names.
pub fn dotted(n: &[Component]) -> String {
    if n.is_empty() {
        return "[anonymous]".into();
    }
    let parts: Vec<String> = n
        .iter()
        .map(|c| match c {
            Component::Str(s) => s.clone(),
            Component::Num(k) => k.to_string(),
        })
        .collect();
    parts.join(".")
}

/// Which build (section 3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Producer {
    pub kernel: String,
    pub version: String,
    /// SHA-256 of the kernel executable.
    pub build: Hash,
    /// Opaque to all but the producer; compared byte for byte.
    pub settings: Vec<u8>,
    pub workers: u64,
    /// PRODUCER flag bit 0 (section 3.1): every trace reads every name of
    /// [`IMPLICIT_BUILTINS`], found when declared before its declaration,
    /// absent otherwise.
    pub implicit_builtins: bool,
    /// Every constant name the build looks up by name: no duplicates, none
    /// anonymous. TRACES' `absent` lists index it.
    pub builtins: Vec<Name>,
}

/// The names a producer with implicit built-ins is read as looking up in
/// every declaration (section 3.1): the union of what Gruszka and Pestka
/// treat by name.
pub const IMPLICIT_BUILTINS: &[&[&str]] = &[
    &["Nat"],
    &["Nat", "zero"],
    &["Nat", "succ"],
    &["Nat", "add"],
    &["Nat", "sub"],
    &["Nat", "mul"],
    &["Nat", "div"],
    &["Nat", "mod"],
    &["Nat", "gcd"],
    &["Nat", "beq"],
    &["Nat", "ble"],
    &["Nat", "land"],
    &["Nat", "lor"],
    &["Nat", "xor"],
    &["Nat", "shiftLeft"],
    &["Nat", "shiftRight"],
    &["Nat", "pow"],
    &["String"],
    &["String", "ofList"],
    &["List"],
    &["List", "nil"],
    &["List", "cons"],
    &["Char"],
    &["Char", "ofNat"],
    &["Bool"],
    &["Bool", "true"],
    &["Bool", "false"],
    &["Eq"],
    &["Eq", "refl"],
    &["Quot"],
    &["Quot", "mk"],
    &["Quot", "lift"],
    &["Quot", "ind"],
    &["outParam"],
    &["semiOutParam"],
    &["optParam"],
    &["autoParam"],
    &["eagerReduce"],
    &["dontcare"],
];

/// A declaration's outcome (section 4).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Outcome {
    NotChecked = 0,
    Accepted = 1,
    Rejected = 2,
    Declined = 3,
    Cancelled = 4,
    /// Accepted, carried by `carry` (section 7).
    Carried = 5,
    /// Written by `carry`: to be checked.
    ToCheck = 6,
}

impl Outcome {
    pub const ALL: [Outcome; 7] = [
        Outcome::NotChecked,
        Outcome::Accepted,
        Outcome::Rejected,
        Outcome::Declined,
        Outcome::Cancelled,
        Outcome::Carried,
        Outcome::ToCheck,
    ];
    pub fn from_byte(b: u8) -> Option<Outcome> {
        Outcome::ALL.get(b as usize).copied()
    }
    /// Whether `carry` may carry it (rule 6).
    pub fn is_accepted(self) -> bool {
        matches!(self, Outcome::Accepted | Outcome::Carried)
    }
    pub fn name(self) -> &'static str {
        match self {
            Outcome::NotChecked => "not checked",
            Outcome::Accepted => "accepted",
            Outcome::Rejected => "rejected",
            Outcome::Declined => "declined",
            Outcome::Cancelled => "cancelled",
            Outcome::Carried => "carried",
            Outcome::ToCheck => "to check",
        }
    }
}

/// A part of a constant (section 5).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Part {
    Sig = 0,
    Value = 1,
    Hints = 2,
}

impl Part {
    pub const ALL: [Part; 3] = [Part::Sig, Part::Value, Part::Hints];
    /// The part of a read entry's low two bits; `None` for 3.
    pub fn from_bits(b: u64) -> Option<Part> {
        Part::ALL.get((b & 3) as usize).copied()
    }
    pub fn name(self) -> &'static str {
        match self {
            Part::Sig => "sig",
            Part::Value => "value",
            Part::Hints => "hints",
        }
    }
}

/// What one declaration's check read (section 6).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Trace {
    /// Flag bit 0: the check used work done for another declaration.
    pub uncarryable: bool,
    /// Flag bit 1: the producer chose not to carry this declaration by its
    /// trace; never carried by it, not an error.
    pub recheck: bool,
    /// Flag bit 2: no trace (section 6): the record lists no reads and no
    /// absences, and the declaration carries only by its static key
    /// (section 7.1). `carry` sets it on what the static key carried; a
    /// producer that cannot trace sets it on every record.
    pub untraced: bool,
    /// Entries `const << 2 | part` ([`Trace::read`]). In any order and with
    /// duplicates when written: the writer sorts and dedups. Ascending
    /// without duplicates when read.
    pub reads: Vec<u64>,
    /// Indexes into PRODUCER's `builtins`: names looked up and not declared
    /// before the declaration. As `reads`, sorted by the writer.
    pub absent: Vec<u32>,
}

impl Trace {
    /// A read entry: part `part` of constant `const_idx`.
    pub fn read(const_idx: u32, part: Part) -> u64 {
        (const_idx as u64) << 2 | part as u64
    }
    /// A read entry's constant and part. The part is `None` for 3, which a
    /// file never holds.
    pub fn split(entry: u64) -> (u64, Option<Part>) {
        (entry >> 2, Part::from_bits(entry))
    }
    /// Appends a read (no sorting: the writer does that).
    pub fn push_read(&mut self, const_idx: u32, part: Part) {
        self.reads.push(Trace::read(const_idx, part));
    }
}

/// The trailer's counts: the bound Susz file's constants, declarations and
/// names (names including id 0).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Counts {
    pub consts: u32,
    pub decls: u32,
    pub names: u32,
}

/// A Kompot file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Kompot {
    pub binding: Binding,
    pub producer: Producer,
    pub counts: Counts,
    /// One per declaration, in declaration order.
    pub outcomes: Vec<Outcome>,
    /// One per declaration, in declaration order.
    pub traces: Vec<Trace>,
}

/// Where an error is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Place {
    Header,
    Trailer,
    Directory,
    Section(u16),
    /// The Kompot file and its Susz file disagree.
    Binding,
}

impl fmt::Display for Place {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Place::Header => f.write_str("header"),
            Place::Trailer => f.write_str("trailer"),
            Place::Directory => f.write_str("directory"),
            Place::Section(id) => f.write_str(&section_name(*id)),
            Place::Binding => f.write_str("binding"),
        }
    }
}

/// A located structural error or decline, as Susz's (`read::Failure`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error {
    pub class: Class,
    pub place: Place,
    /// Absolute byte offset of the offending field (0 for a binding error).
    pub offset: u64,
    /// The record's number in its section from 1 (0: none), or the
    /// directory entry's.
    pub record: u64,
    pub message: String,
}

impl Error {
    /// Whether the file is beyond this reader rather than malformed.
    pub fn declines(&self) -> bool {
        self.class.declines()
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} @ {}: ", self.place, self.offset)?;
        if self.record > 0 {
            match self.place {
                Place::Directory => write!(f, "entry {}: ", self.record)?,
                Place::Section(_) => write!(f, "record {}: ", self.record)?,
                _ => {}
            }
        }
        write!(f, "{} ({})", self.message, self.class.name())
    }
}

impl std::error::Error for Error {}

impl From<read::Failure> for Error {
    // framing errors: header, trailer and directory only
    fn from(f: read::Failure) -> Error {
        let place = match f.place {
            read::Place::Header => Place::Header,
            read::Place::Trailer => Place::Trailer,
            read::Place::Directory => Place::Directory,
            read::Place::Section(id) => Place::Section(id),
        };
        Error {
            class: f.class,
            place,
            offset: f.offset,
            record: f.record,
            message: f.message,
        }
    }
}

// ---------------------------------------------------------------------------
// Writing

fn put_bytes(out: &mut Vec<u8>, b: &[u8]) {
    put_varint(out, b.len() as u64);
    out.extend_from_slice(b);
}

fn put_name(out: &mut Vec<u8>, n: &[Component]) {
    put_varint(out, n.len() as u64);
    for c in n {
        match c {
            Component::Str(s) => {
                out.push(0);
                put_bytes(out, s.as_bytes());
            }
            Component::Num(k) => {
                out.push(1);
                put_varint(out, *k);
            }
        }
    }
}

impl Kompot {
    /// BINDING, PRODUCER, OUTCOMES, TRACES and INDUCTIVE_NAMES. Each
    /// trace's reads and absent list are sorted and deduplicated on the way.
    ///
    /// Panics on what no valid file holds: not one outcome and one trace
    /// per declaration, a read of part 3 or of a constant not below the
    /// count, an absent index not below the builtins', a duplicate or
    /// anonymous builtin. Those are a writer's mistakes, not data.
    pub fn to_bytes(&self) -> Vec<u8> {
        assert_eq!(
            self.outcomes.len() as u64,
            self.counts.decls as u64,
            "OUTCOMES holds one byte per declaration"
        );
        assert_eq!(
            self.traces.len() as u64,
            self.counts.decls as u64,
            "TRACES holds one record per declaration"
        );
        let mut seen = std::collections::HashSet::new();
        for n in &self.producer.builtins {
            assert!(!n.is_empty(), "a builtin is not the anonymous name");
            assert!(seen.insert(n), "builtin {} listed twice", dotted(n));
        }
        let c = self.counts;
        let [binding, producer, outcomes, traces] = self.bodies();
        assemble(
            &[
                (SEC_BINDING, MUST_UNDERSTAND, &binding),
                (SEC_PRODUCER, MUST_UNDERSTAND, &producer),
                (SEC_OUTCOMES, MUST_UNDERSTAND, &outcomes),
                (SEC_TRACES, MUST_UNDERSTAND, &traces),
                (SEC_INDUCTIVE_NAMES, MUST_UNDERSTAND, &[]),
            ],
            [c.consts, c.decls, c.names, 0],
        )
    }

    /// The bodies of BINDING, PRODUCER, OUTCOMES and TRACES.
    fn bodies(&self) -> [Vec<u8>; 4] {
        let mut binding = Vec::with_capacity(64);
        binding.extend_from_slice(&self.binding.susz_sha256);
        binding.extend_from_slice(&self.binding.carried_from);
        let p = &self.producer;
        let mut producer = Vec::new();
        put_bytes(&mut producer, p.kernel.as_bytes());
        put_bytes(&mut producer, p.version.as_bytes());
        producer.extend_from_slice(&p.build);
        put_bytes(&mut producer, &p.settings);
        put_varint(&mut producer, p.workers);
        put_varint(&mut producer, p.implicit_builtins as u64);
        put_varint(&mut producer, p.builtins.len() as u64);
        for n in &p.builtins {
            put_name(&mut producer, n);
        }
        let outcomes = self.outcomes.iter().map(|&o| o as u8).collect();
        let traces = traces_body(
            &self.traces,
            self.counts.consts,
            self.producer.builtins.len(),
        );
        [binding, producer, outcomes, traces]
    }
}

/// TRACES' body: each trace's reads sorted, deduplicated and written as
/// differences, its absent list sorted and deduplicated.
fn traces_body(traces: &[Trace], consts: u32, builtins: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(traces.len() * 4);
    let mut r: Vec<u64> = Vec::new();
    let mut a: Vec<u32> = Vec::new();
    for t in traces {
        assert!(
            !t.untraced || t.absent.is_empty(),
            "an untraced record lists absences"
        );
        put_varint(
            &mut out,
            t.uncarryable as u64 | (t.recheck as u64) << 1 | (t.untraced as u64) << 2,
        );
        r.clear();
        r.extend_from_slice(&t.reads);
        r.sort_unstable();
        r.dedup();
        put_varint(&mut out, r.len() as u64);
        let mut prev = 0;
        for &x in &r {
            assert!(x & 3 != 3, "a read of part 3");
            assert!(
                x >> 2 < consts as u64,
                "a read of constant {} of {consts}",
                x >> 2
            );
            put_varint(&mut out, x - prev);
            prev = x;
        }
        a.clear();
        a.extend_from_slice(&t.absent);
        a.sort_unstable();
        a.dedup();
        put_varint(&mut out, a.len() as u64);
        for &x in &a {
            assert!((x as usize) < builtins, "absent builtin {x} of {builtins}");
            put_varint(&mut out, x as u64);
        }
    }
    out
}

/// Header, the sections in the order given, trailer.
fn assemble(sections: &[(u16, u16, &[u8])], counts: [u32; 4]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&MAGIC);
    out.extend_from_slice(&MAJOR.to_le_bytes());
    out.extend_from_slice(&[0; 6]);
    let mut dir = Vec::new();
    for &(id, flags, body) in sections {
        dir.push((id, flags, out.len() as u64, body.len() as u64));
        out.extend_from_slice(body);
    }
    for x in counts {
        out.extend_from_slice(&x.to_le_bytes());
    }
    out.extend_from_slice(&(dir.len() as u32).to_le_bytes());
    for (id, flags, off, len) in dir {
        out.extend_from_slice(&id.to_le_bytes());
        out.extend_from_slice(&flags.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&off.to_le_bytes());
        out.extend_from_slice(&len.to_le_bytes());
    }
    let tlen = 16 + 4 + ENTRY_LEN as u32 * sections.len() as u32 + 8;
    out.extend_from_slice(&tlen.to_le_bytes());
    out.extend_from_slice(&END_MAGIC);
    out
}

// ---------------------------------------------------------------------------
// Reading

/// A reader of one section's fields, every rule of Susz section 3.
struct Cur<'a> {
    b: &'a [u8],
    p: usize,
    end: usize,
    id: u16,
    rec: u64,
}

impl<'a> Cur<'a> {
    fn new(b: &'a [u8], s: Section) -> Cur<'a> {
        Cur {
            b,
            p: s.offset as usize,
            end: (s.offset + s.length) as usize,
            id: s.id,
            rec: 0,
        }
    }
    fn err(&self, class: Class, at: usize, m: impl Into<String>) -> Error {
        Error {
            class,
            place: Place::Section(self.id),
            offset: at as u64,
            record: self.rec,
            message: m.into(),
        }
    }
    fn left(&self) -> usize {
        self.end - self.p
    }
    fn varint(&mut self, what: &str) -> Result<u64, Error> {
        let at = self.p;
        get_varint(self.b, &mut self.p, self.end).map_err(|e| {
            let (c, m) = match e {
                VarintError::Truncated => (Class::Truncated, "runs past the end of the section"),
                VarintError::NonMinimal => (Class::VarintNonMinimal, "is not minimal"),
                VarintError::Overflow => (Class::VarintOverflow, "is not below 2^64"),
            };
            self.err(c, at, format!("{what}: the varint {m}"))
        })
    }
    fn take(&mut self, n: usize, what: &str) -> Result<&'a [u8], Error> {
        if n > self.left() {
            return Err(self.err(
                Class::Truncated,
                self.p,
                format!("{what}: {n} bytes run past the end of the section"),
            ));
        }
        let s = &self.b[self.p..self.p + n];
        self.p += n;
        Ok(s)
    }
    fn bytes(&mut self, what: &str) -> Result<&'a [u8], Error> {
        let n = self.varint(what)?;
        // never trust a length for allocation: take checks the bytes exist
        self.take(usize::try_from(n).unwrap_or(usize::MAX), what)
    }
    fn string(&mut self, what: &str) -> Result<String, Error> {
        let at = self.p;
        let b = self.bytes(what)?;
        match std::str::from_utf8(b) {
            Ok(s) => Ok(s.to_string()),
            Err(_) => Err(self.err(Class::Utf8, at, format!("{what} is not well-formed UTF-8"))),
        }
    }
    fn hash(&mut self, what: &str) -> Result<Hash, Error> {
        Ok(self.take(32, what)?.try_into().unwrap())
    }
    fn byte(&mut self, what: &str) -> Result<(usize, u8), Error> {
        let at = self.p;
        Ok((at, self.take(1, what)?[0]))
    }
    /// A count of items each at least `min` bytes long, checked against the
    /// bytes left before anything is reserved for it.
    fn count(&mut self, min: usize, what: &str) -> Result<usize, Error> {
        let at = self.p;
        let n = self.varint(what)?;
        if n > (self.left() / min) as u64 {
            return Err(self.err(
                Class::Truncated,
                at,
                format!(
                    "{what}: {n} items do not fit in the {} bytes left",
                    self.left()
                ),
            ));
        }
        Ok(n as usize)
    }
    fn done(&self) -> Result<(), Error> {
        if self.p != self.end {
            return Err(Error {
                record: 0,
                ..self.err(
                    Class::Leftover,
                    self.p,
                    format!(
                        "{} bytes left over at the end of the section",
                        self.end - self.p
                    ),
                )
            });
        }
        Ok(())
    }
}

fn read_name(c: &mut Cur<'_>) -> Result<Name, Error> {
    // a component is a tag and at least one byte
    let n = c.count(2, "a name's component count")?;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        let (at, tag) = c.byte("a component's tag")?;
        out.push(match tag {
            0 => Component::Str(c.string("a string component")?),
            1 => Component::Num(c.varint("a number component")?),
            t => return Err(c.err(Class::Enum, at, format!("component tag {t} is not 0 or 1"))),
        });
    }
    Ok(out)
}

impl Kompot {
    /// Reads a file with every structural check of rule 8 (section 2.1):
    /// framing as Susz, every field's encoding, counts that can be real,
    /// one outcome and one trace per declaration, sorted lists, indexes in
    /// range, no bytes left over in a section, outcomes 5 and 6 only in a
    /// carried file. Major other than 0 and an unknown must-understand
    /// section decline; an unknown section without the flag is skipped.
    ///
    /// Sections are read in directory order. The two checks that need
    /// another section (an outcome against BINDING, an absent index against
    /// PRODUCER's builtins) are made after all of them, in that order:
    /// OUTCOMES against BINDING, then TRACES against PRODUCER.
    pub fn read(bytes: &[u8]) -> Result<Kompot, Error> {
        read_file(bytes, None)
    }

    /// [`Kompot::read`], with every check, keeping the reads of only the
    /// declarations `keep` picks: once OUTCOMES is read, `keep` is given
    /// the outcomes and says, per declaration, whose reads TRACES keeps
    /// (a declaration past the end of what it gives is kept). The others'
    /// reads are checked as they are read and left empty. For a kernel
    /// that needs the reads of a sample only (`--drink`): a carried file
    /// lists the Merkle closure of every declaration carried by its static
    /// key, millions of reads on a CFSG slice. When TRACES comes before
    /// OUTCOMES in the directory, `keep` is not called and every
    /// declaration's reads are kept. Not for writing again: the reads left
    /// empty would be written empty.
    pub fn read_keeping(
        bytes: &[u8],
        keep: &mut dyn FnMut(&[Outcome]) -> Vec<bool>,
    ) -> Result<Kompot, Error> {
        read_file(bytes, Some(keep))
    }
}

/// Which declarations' reads [`Kompot::read_keeping`] keeps, from the
/// outcomes.
type Keep<'a> = &'a mut dyn FnMut(&[Outcome]) -> Vec<bool>;

fn read_file(bytes: &[u8], mut keep: Option<Keep>) -> Result<Kompot, Error> {
    let (raw, sections, ts) = read::frame(bytes, &FRAMING)?;
    let tr = |class, k: u64, m: String| Error {
        class,
        place: Place::Trailer,
        offset: ts + k,
        record: 0,
        message: m,
    };
    if raw[3] != 0 {
        return Err(tr(Class::Reserved, 12, "reserved count is not zero".into()));
    }
    let counts = Counts {
        consts: raw[0],
        decls: raw[1],
        names: raw[2],
    };
    // every declaration declares a constant of its own name, and names
    // count the anonymous one too
    if counts.consts < counts.decls {
        return Err(tr(
            Class::Counts,
            0,
            format!(
                "{} constants for {} declarations",
                counts.consts, counts.decls
            ),
        ));
    }
    if counts.names <= counts.consts {
        return Err(tr(
            Class::Counts,
            8,
            format!("{} names for {} constants", counts.names, counts.consts),
        ));
    }
    let mut binding = None;
    let mut producer = None;
    let mut outcomes = None;
    let mut traces = None;
    // the first record with outcome 5 or 6, and the absent indexes larger
    // than every one before them, for the checks against other sections
    let mut carried_outcome: Option<(usize, u64, u8)> = None;
    let mut absent_max: Vec<(usize, u64, u64)> = Vec::new();
    for &s in &sections {
        match s.id {
            SEC_BINDING => binding = Some(read_binding(bytes, s)?),
            SEC_PRODUCER => producer = Some(read_producer(bytes, s)?),
            SEC_OUTCOMES => outcomes = Some(read_outcomes(bytes, s, counts, &mut carried_outcome)?),
            SEC_TRACES => {
                let kept = match (keep.as_mut(), outcomes.as_ref()) {
                    (Some(f), Some(o)) => Some(f(o)),
                    _ => None,
                };
                traces = Some(read_traces(bytes, s, counts, &mut absent_max, kept.as_deref())?)
            }
            SEC_INDUCTIVE_NAMES => Cur::new(bytes, s).done()?,
            // reserved ids without must-understand (the framing declined
            // those with it)
            _ => {}
        }
    }
    // FRAMING requires all four
    let (binding, producer, outcomes, traces) = (
        binding.unwrap(),
        producer.unwrap(),
        outcomes.unwrap(),
        traces.unwrap(),
    );
    let mut late: Vec<Error> = Vec::new();
    if let (true, Some((at, rec, o))) = (binding.carried_from == [0; 32], carried_outcome) {
        late.push(Error {
            class: Class::Outcome,
            place: Place::Section(SEC_OUTCOMES),
            offset: at as u64,
            record: rec,
            message: format!(
                "outcome {o} ({}) in a file no carry wrote (carried-from is zero)",
                Outcome::from_byte(o).unwrap().name()
            ),
        });
    }
    let nb = producer.builtins.len() as u64;
    if let Some(&(at, rec, x)) = absent_max.iter().find(|m| m.2 >= nb) {
        late.push(Error {
            class: Class::Range,
            place: Place::Section(SEC_TRACES),
            offset: at as u64,
            record: rec,
            message: format!("absent builtin {x}: PRODUCER lists {nb} builtins"),
        });
    }
    // in the order pushed: OUTCOMES, then TRACES, wherever they lie
    if let Some(e) = late.into_iter().next() {
        return Err(e);
    }
    Ok(Kompot {
        binding,
        producer,
        counts,
        outcomes,
        traces,
    })
}

fn read_binding(bytes: &[u8], s: Section) -> Result<Binding, Error> {
    let mut c = Cur::new(bytes, s);
    let b = Binding {
        susz_sha256: c.hash("susz-sha256")?,
        carried_from: c.hash("carried-from")?,
    };
    c.done()?;
    Ok(b)
}

fn read_producer(bytes: &[u8], s: Section) -> Result<Producer, Error> {
    let mut c = Cur::new(bytes, s);
    let kernel = c.string("kernel")?;
    let version = c.string("version")?;
    let build = c.hash("build")?;
    let settings = c.bytes("settings")?.to_vec();
    let workers = c.varint("workers")?;
    let at = c.p;
    let flags = c.varint("flags")?;
    if flags > 1 {
        return Err(c.err(
            Class::Flags,
            at,
            format!("flags {flags:#x}: only bit 0 (implicit built-ins) is defined"),
        ));
    }
    // a name is at least its count
    let nb = c.count(1, "builtins")?;
    let mut builtins = Vec::with_capacity(nb);
    let mut seen = std::collections::HashMap::new();
    for k in 0..nb {
        c.rec = k as u64 + 1;
        let at = c.p;
        let n = read_name(&mut c)?;
        // TRACES' absent lists name builtins by index: one name, one index
        if n.is_empty() {
            return Err(c.err(
                Class::AnonymousName,
                at,
                "a builtin with no component (the anonymous name)",
            ));
        }
        if let Some(j) = seen.insert(n.clone(), k) {
            return Err(c.err(
                Class::DuplicateName,
                at,
                format!("builtin {} is builtin {} again", dotted(&n), j + 1),
            ));
        }
        builtins.push(n);
    }
    c.rec = 0;
    c.done()?;
    Ok(Producer {
        kernel,
        version,
        build,
        settings,
        workers,
        implicit_builtins: flags == 1,
        builtins,
    })
}

fn read_outcomes(
    bytes: &[u8],
    s: Section,
    counts: Counts,
    carried: &mut Option<(usize, u64, u8)>,
) -> Result<Vec<Outcome>, Error> {
    let mut c = Cur::new(bytes, s);
    // one byte a declaration
    if (counts.decls as u64) > s.length {
        return Err(c.err(
            Class::Truncated,
            s.offset as usize,
            format!(
                "{} declarations do not fit in {} bytes",
                counts.decls, s.length
            ),
        ));
    }
    let mut outcomes = Vec::with_capacity(counts.decls as usize);
    for d in 0..counts.decls as u64 {
        c.rec = d + 1;
        let (at, o) = c.byte("outcome")?;
        let Some(outcome) = Outcome::from_byte(o) else {
            return Err(c.err(Class::Enum, at, format!("outcome {o} is not 0-6")));
        };
        if o >= 5 && carried.is_none() {
            *carried = Some((at, c.rec, o));
        }
        outcomes.push(outcome);
    }
    c.rec = 0;
    c.done()?;
    Ok(outcomes)
}

fn read_traces(
    bytes: &[u8],
    s: Section,
    counts: Counts,
    absent_max: &mut Vec<(usize, u64, u64)>,
    keep: Option<&[bool]>,
) -> Result<Vec<Trace>, Error> {
    let mut c = Cur::new(bytes, s);
    // a record is at least 3 bytes: flags and two counts
    if (counts.decls as u64) > s.length / 3 {
        return Err(c.err(
            Class::Truncated,
            s.offset as usize,
            format!(
                "{} declarations do not fit in {} bytes",
                counts.decls, s.length
            ),
        ));
    }
    let consts = counts.consts as u64;
    let mut out = Vec::with_capacity(counts.decls as usize);
    let mut top: Option<u64> = None;
    for d in 0..counts.decls as u64 {
        c.rec = d + 1;
        let at = c.p;
        let flags = c.varint("flags")?;
        if flags > 7 {
            return Err(c.err(
                Class::Flags,
                at,
                format!(
                    "flags {flags:#x}: only bits 0 (uncarryable), 1 (recheck) and 2 (untraced) are defined"
                ),
            ));
        }
        // an entry is at least a byte
        let n = c.count(1, "reads")?;
        // the reads of a declaration `keep` leaves out: checked, not kept
        let store = keep.is_none_or(|k| k.get(d as usize).copied().unwrap_or(true));
        let mut reads = Vec::with_capacity(if store { n } else { 0 });
        let mut prev = 0u64;
        for k in 0..n {
            let at = c.p;
            let delta = c.varint("a read")?;
            if k > 0 && delta == 0 {
                return Err(c.err(Class::Order, at, "a read listed twice (difference 0)"));
            }
            let Some(x) = prev.checked_add(delta) else {
                return Err(c.err(Class::Range, at, "a read past 2^64"));
            };
            let (ci, part) = Trace::split(x);
            if part.is_none() {
                return Err(c.err(
                    Class::Range,
                    at,
                    format!("a read of part 3 of constant {ci}"),
                ));
            }
            if ci >= consts {
                return Err(c.err(
                    Class::Range,
                    at,
                    format!("a read of constant {ci}: the file has {consts}"),
                ));
            }
            if store {
                reads.push(x);
            }
            prev = x;
        }
        let n = c.count(1, "absent")?;
        let mut absent = Vec::with_capacity(n);
        let mut last: Option<u64> = None;
        for _ in 0..n {
            let at = c.p;
            let x = c.varint("an absent builtin")?;
            if last.is_some_and(|l| x <= l) {
                return Err(c.err(
                    Class::Order,
                    at,
                    format!("absent builtin {x} after {}", last.unwrap()),
                ));
            }
            last = Some(x);
            // checked against PRODUCER after every section is read
            if top.is_none_or(|t| x > t) {
                top = Some(x);
                absent_max.push((at, c.rec, x));
            }
            // above u32 it is out of range whatever PRODUCER says
            absent.push(x.min(u32::MAX as u64) as u32);
        }
        // an untraced record's reads are the Merkle closure `carry` lists
        // for the trap (section 7.1); it has no absences
        if flags & 4 != 0 && !absent.is_empty() {
            return Err(c.err(
                Class::Flags,
                at,
                "an untraced record (flag bit 2) lists absences",
            ));
        }
        out.push(Trace {
            uncarryable: flags & 1 != 0,
            recheck: flags & 2 != 0,
            untraced: flags & 4 != 0,
            reads,
            absent,
        });
    }
    c.rec = 0;
    c.done()?;
    Ok(out)
}

// ---------------------------------------------------------------------------
// The bound Susz file

/// What a Kompot file needs of its Susz file: the counts, and the dotted
/// name of each declaration's first constant (the name it is known by).
#[derive(Debug, Clone, Default)]
pub struct SuszSide {
    pub counts: Counts,
    /// Per declaration, how many constants it declares (in record order:
    /// what numbers a kernel's constants, section 5).
    pub decl_consts: Vec<u32>,
    /// Empty unless asked for.
    pub decl_names: Vec<String>,
}

/// One pass over a Susz file's MAIN (with every check of the reader, proof
/// blocks not decoded): its counts and, with `names`, its declarations'
/// names.
pub fn susz_side(bytes: &[u8], names: bool) -> Result<SuszSide, read::Failure> {
    let f = File::open(bytes)?;
    let mut m = f.main();
    let mut consts = 0u64;
    let mut first = Vec::new();
    let mut decl_consts = Vec::new();
    for ev in &mut m {
        if let Event::Decl { decl, .. } = ev? {
            let (n, head) = match &decl {
                Decl::Axiom { head, .. }
                | Decl::Defn { head, .. }
                | Decl::Thm { head, .. }
                | Decl::Opaque { head, .. }
                | Decl::Quot { head, .. }
                | Decl::ThmBlock { head, .. } => (1, head.name),
                // types, then constructors, then recursors (section 2)
                Decl::Inductive(i) => (
                    i.types.len() + i.ctors.len() + i.recs.len(),
                    i.types[0].head.name,
                ),
            };
            consts += n as u64;
            decl_consts.push(n as u32);
            if names {
                first.push(head);
            }
        }
    }
    let st = m.state();
    let decl_names = first.iter().map(|&n| st.name_display(bytes, n)).collect();
    Ok(SuszSide {
        counts: Counts {
            // a file's constants are below 2^32: each has its own name id
            consts: consts as u32,
            decls: f.counts[3],
            names: f.counts[0],
        },
        decl_consts,
        decl_names,
    })
}

impl Kompot {
    /// Rule 1, the cheap half: the trailer's counts are the Susz file's.
    pub fn check_counts(&self, susz: &Counts) -> Result<(), Error> {
        let k = &self.counts;
        let mut diff = Vec::new();
        for (what, a, b) in [
            ("constants", k.consts, susz.consts),
            ("declarations", k.decls, susz.decls),
            ("names", k.names, susz.names),
        ] {
            if a != b {
                diff.push(format!("{a} {what} (the Susz file: {b})"));
            }
        }
        if diff.is_empty() {
            return Ok(());
        }
        Err(Error {
            class: Class::Counts,
            place: Place::Binding,
            offset: 0,
            record: 0,
            message: format!("bound to another Susz file: {}", diff.join(", ")),
        })
    }

    /// Rule 1 for `carry` and a checker using carried outcomes: BINDING's
    /// SHA-256 is the Susz file's ([`sha256_file`] computes it).
    pub fn check_sha256(&self, susz_sha256: &Hash) -> Result<(), Error> {
        if &self.binding.susz_sha256 == susz_sha256 {
            return Ok(());
        }
        Err(Error {
            class: Class::Binding,
            place: Place::Binding,
            offset: 0,
            record: 0,
            message: format!(
                "bound to a Susz file of SHA-256 {}, this one's is {}",
                crate::digest::hex(&self.binding.susz_sha256),
                crate::digest::hex(susz_sha256)
            ),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(target_os = "macos")]
    #[test]
    fn a_copy_of_the_executable_is_not_the_image_running() {
        let exe = std::env::current_exe().unwrap();
        assert!(pin_image(&exe).is_ok());
        let copy = std::env::temp_dir().join(format!("susz-exe-copy-{}", std::process::id()));
        std::fs::copy(&exe, &copy).unwrap();
        let e = pin_image(&copy).err().expect("a copy is another file");
        assert!(e.to_string().contains("not the file this process runs"), "{e}");
        let _ = std::fs::remove_file(&copy);
    }

    fn sample() -> Kompot {
        Kompot {
            binding: Binding {
                susz_sha256: [7; 32],
                carried_from: [0; 32],
            },
            producer: Producer {
                kernel: "gruszka".into(),
                version: "0.2.8".into(),
                build: [9; 32],
                settings: b"SK_ORDER=file\n".to_vec(),
                workers: 2,
                implicit_builtins: false,
                builtins: vec![
                    name(&["Nat"]),
                    name(&["Nat", "succ"]),
                    vec![Component::Str("x".into()), Component::Num(3)],
                ],
            },
            counts: Counts {
                consts: 5,
                decls: 3,
                names: 9,
            },
            outcomes: vec![Outcome::Accepted, Outcome::Rejected, Outcome::Cancelled],
            // as a reader gives them back: sorted, no duplicates
            traces: sample_traces()
                .into_iter()
                .map(|mut t| {
                    t.reads.sort_unstable();
                    t.reads.dedup();
                    t.absent.sort_unstable();
                    t.absent.dedup();
                    t
                })
                .collect(),
        }
    }

    fn sample_traces() -> Vec<Trace> {
        vec![
            Trace {
                uncarryable: false,
                recheck: false,
                untraced: false,
                // unsorted, with a duplicate: the writer sorts and dedups
                reads: vec![
                    Trace::read(4, Part::Value),
                    Trace::read(0, Part::Sig),
                    Trace::read(4, Part::Value),
                    Trace::read(2, Part::Hints),
                ],
                absent: vec![2, 0, 2],
            },
            Trace::default(),
            Trace {
                uncarryable: true,
                recheck: true,
                untraced: false,
                reads: vec![Trace::read(1, Part::Sig)],
                absent: vec![],
            },
        ]
    }

    const COUNTS: [u32; 4] = [5, 3, 9, 0];

    const MU: u16 = MUST_UNDERSTAND;

    /// `k`'s four sections, in file order, with `f` applied to their
    /// bodies, and `counts`.
    fn sections_of(k: &Kompot, f: impl FnOnce(&mut [Vec<u8>; 4]), counts: [u32; 4]) -> Vec<u8> {
        let mut b = k.bodies();
        f(&mut b);
        assemble(
            &[
                (SEC_BINDING, MU, &b[0]),
                (SEC_PRODUCER, MU, &b[1]),
                (SEC_OUTCOMES, MU, &b[2]),
                (SEC_TRACES, MU, &b[3]),
            ],
            counts,
        )
    }

    /// sample()'s sections with `f` applied to their bodies, and `counts`.
    fn with(f: impl FnOnce(&mut [Vec<u8>; 4]), counts: [u32; 4]) -> Vec<u8> {
        sections_of(&sample(), f, counts)
    }

    /// sample()'s sections with a TRACES of `traces`'s bytes.
    fn with_traces(traces: &[u8]) -> Vec<u8> {
        with(|b| b[3] = traces.to_vec(), COUNTS)
    }

    /// A TRACES body of raw fields: (flags, read varints as written,
    /// absent varints), one per declaration.
    fn raw_traces(recs: &[(u64, &[u64], &[u64])]) -> Vec<u8> {
        let mut out = Vec::new();
        for (flags, reads, absent) in recs {
            put_varint(&mut out, *flags);
            put_varint(&mut out, reads.len() as u64);
            for &x in *reads {
                put_varint(&mut out, x);
            }
            put_varint(&mut out, absent.len() as u64);
            for &x in *absent {
                put_varint(&mut out, x);
            }
        }
        out
    }

    fn class_of(b: &[u8]) -> Class {
        Kompot::read(b).expect_err("must fail").class
    }

    /// Where the directory's entry `i` starts.
    fn entry(b: &[u8], i: usize) -> usize {
        let tl = u32::from_le_bytes(b[b.len() - 8..b.len() - 4].try_into().unwrap()) as usize;
        b.len() - tl + 20 + 24 * i
    }

    /// PRODUCER's field offsets in sample(): settings length, builtins
    /// count.
    const SETTINGS: usize = 1 + 7 + 1 + 5 + 32;
    /// PRODUCER's flags, after settings and workers
    const PFLAGS: usize = SETTINGS + 1 + 14 + 1;
    const BUILTINS: usize = PFLAGS + 1;

    #[test]
    fn round_trip() {
        let k = sample();
        let b = k.to_bytes();
        assert_eq!(&b[..8], &MAGIC);
        assert_eq!(&b[b.len() - 4..], &END_MAGIC);
        assert_eq!(Kompot::read(&b).unwrap(), k);
        let mut e = sample();
        e.producer.builtins.clear();
        e.producer.settings.clear();
        e.binding.carried_from = [1; 32];
        e.counts = Counts {
            consts: 0,
            decls: 0,
            names: 1,
        };
        e.outcomes.clear();
        e.traces.clear();
        assert_eq!(Kompot::read(&e.to_bytes()).unwrap(), e);
        for o in Outcome::ALL {
            let mut k = sample();
            k.outcomes[0] = o;
            // 5 and 6 only in a carried file
            k.binding.carried_from = [1; 32];
            assert_eq!(Kompot::read(&k.to_bytes()).unwrap().outcomes[0], o);
        }
        // OUTCOMES is one byte a declaration
        let b = sample().bodies();
        assert_eq!(b[2], vec![1, 2, 4]);
        // the sections in another order tile as well
        let r = assemble(
            &[
                (SEC_OUTCOMES, MU, &b[2]),
                (SEC_TRACES, MU, &b[3]),
                (SEC_PRODUCER, MU, &b[1]),
                (SEC_BINDING, MU, &b[0]),
            ],
            COUNTS,
        );
        assert_eq!(Kompot::read(&r).unwrap(), sample());
    }

    #[test]
    fn traces_round_trip() {
        let mut k = sample();
        k.traces = sample_traces();
        let b = k.to_bytes();
        let r = Kompot::read(&b).unwrap();
        let t = &r.traces;
        // read back sorted and deduplicated
        assert_eq!(
            t[0].reads,
            vec![
                Trace::read(0, Part::Sig),
                Trace::read(2, Part::Hints),
                Trace::read(4, Part::Value)
            ]
        );
        assert_eq!(t[0].absent, vec![0, 2]);
        assert_eq!(t[1], Trace::default());
        assert_eq!(t[2], sample_traces()[2]);
        assert_eq!(Trace::split(t[0].reads[1]), (2, Some(Part::Hints)));
        // what is written: differences from 0, then from the one before
        let body = raw_traces(&[(0, &[0, 10, 7], &[0, 2]), (0, &[], &[]), (3, &[4], &[])]);
        assert_eq!(Kompot::read(&with_traces(&body)).unwrap(), r);
        // TRACES first in the directory: absent indexes are still checked
        // against PRODUCER, read after it
        let s = sample().bodies();
        let r2 = assemble(
            &[
                (SEC_TRACES, MU, &body),
                (SEC_OUTCOMES, MU, &s[2]),
                (SEC_PRODUCER, MU, &s[1]),
                (SEC_BINDING, MU, &s[0]),
            ],
            COUNTS,
        );
        assert_eq!(Kompot::read(&r2).unwrap(), r);
        let bad = raw_traces(&[(0, &[], &[3]), (0, &[], &[]), (0, &[], &[])]);
        let r3 = assemble(
            &[
                (SEC_TRACES, MU, &bad),
                (SEC_PRODUCER, MU, &s[1]),
                (SEC_OUTCOMES, MU, &s[2]),
                (SEC_BINDING, MU, &s[0]),
            ],
            COUNTS,
        );
        let e = Kompot::read(&r3).unwrap_err();
        assert_eq!(
            (e.class, e.place, e.record),
            (Class::Range, Place::Section(SEC_TRACES), 1)
        );
    }

    #[test]
    fn read_keeping_keeps_the_reads_picked_and_checks_the_rest() {
        let mut k = sample();
        k.traces = sample_traces();
        let b = k.to_bytes();
        let all = Kompot::read(&b).unwrap();
        let mut seen = Vec::new();
        let r = Kompot::read_keeping(&b, &mut |o| {
            seen = o.to_vec();
            vec![false, true]
        })
        .unwrap();
        assert_eq!(seen, all.outcomes);
        // declaration 0 left out, 1 kept, 2 past what keep gave: kept
        assert!(r.traces[0].reads.is_empty());
        assert_eq!(r.traces[0].absent, all.traces[0].absent);
        assert_eq!(r.traces[1..], all.traces[1..]);
        assert_eq!((&r.binding, &r.producer, &r.outcomes), (&all.binding, &all.producer, &all.outcomes));
        // a read out of range in a declaration left out is still an error
        let bad = raw_traces(&[(0, &[0, 40], &[]), (0, &[], &[]), (0, &[], &[])]);
        let e = Kompot::read_keeping(&with_traces(&bad), &mut |_| vec![false; 3]).unwrap_err();
        assert_eq!(
            (e.class, e.place, e.record),
            (Class::Range, Place::Section(SEC_TRACES), 1)
        );
        // TRACES before OUTCOMES: keep is not called, every read kept
        let body = raw_traces(&[(0, &[0, 10, 7], &[0, 2]), (0, &[], &[]), (3, &[4], &[])]);
        let s = sample().bodies();
        let r2 = assemble(
            &[
                (SEC_TRACES, MU, &body),
                (SEC_OUTCOMES, MU, &s[2]),
                (SEC_PRODUCER, MU, &s[1]),
                (SEC_BINDING, MU, &s[0]),
            ],
            COUNTS,
        );
        let mut called = false;
        let r3 = Kompot::read_keeping(&r2, &mut |_| {
            called = true;
            vec![false; 3]
        })
        .unwrap();
        assert!(!called);
        assert_eq!(r3, Kompot::read(&r2).unwrap());
    }

    #[test]
    #[should_panic(expected = "listed twice")]
    fn writer_refuses_duplicate_builtins() {
        let mut k = sample();
        k.producer.builtins.push(name(&["Nat"]));
        k.to_bytes();
    }

    #[test]
    #[should_panic(expected = "part 3")]
    fn writer_refuses_part_3() {
        let mut k = sample();
        k.traces[1].reads.push(7);
        k.to_bytes();
    }

    #[test]
    #[should_panic(expected = "one record per declaration")]
    fn writer_refuses_missing_traces() {
        let mut k = sample();
        k.traces.pop();
        k.to_bytes();
    }

    #[test]
    fn traces_fields() {
        let t = |recs: &[(u64, &[u64], &[u64])]| class_of(&with_traces(&raw_traces(recs)));
        let ok: (u64, &[u64], &[u64]) = (0, &[], &[]);
        // flags: bit 3 set; bit 2 (untraced) with an absence (a read is
        // the Merkle closure carry lists, allowed)
        assert_eq!(t(&[(8, &[], &[]), ok, ok]), Class::Flags);
        assert!(Kompot::read(&with_traces(&raw_traces(&[(4, &[4], &[]), ok, ok]))).is_ok());
        assert_eq!(t(&[(4, &[], &[0]), ok, ok]), Class::Flags);
        assert_eq!(t(&[(13, &[], &[]), ok, ok]), Class::Flags);
        assert_eq!(t(&[(8, &[], &[]), ok, ok]), Class::Flags);
        // reads: a difference of 0 after the first, part 3, a constant
        // past the count (5 constants: 5 << 2 = 20), past 2^64
        assert_eq!(t(&[(0, &[0, 0], &[]), ok, ok]), Class::Order);
        assert_eq!(t(&[(0, &[4, 0], &[]), ok, ok]), Class::Order);
        assert!(Kompot::read(&with_traces(&raw_traces(&[(0, &[0, 1], &[]), ok, ok]))).is_ok());
        assert_eq!(t(&[(0, &[3], &[]), ok, ok]), Class::Range);
        assert_eq!(t(&[(0, &[19], &[]), ok, ok]), Class::Range);
        assert_eq!(t(&[(0, &[20], &[]), ok, ok]), Class::Range);
        assert_eq!(t(&[(0, &[16, 4], &[]), ok, ok]), Class::Range);
        assert_eq!(t(&[(0, &[4, u64::MAX], &[]), ok, ok]), Class::Range);
        // absent: not ascending, a duplicate, past the 3 builtins
        assert_eq!(t(&[(0, &[], &[1, 0]), ok, ok]), Class::Order);
        assert_eq!(t(&[(0, &[], &[1, 1]), ok, ok]), Class::Order);
        assert_eq!(t(&[(0, &[], &[3]), ok, ok]), Class::Range);
        assert_eq!(t(&[(0, &[], &[u64::MAX]), ok, ok]), Class::Range);
        // the error is at the first record that breaks a rule
        let e = Kompot::read(&with_traces(&raw_traces(&[ok, ok, (0, &[], &[0, 5])]))).unwrap_err();
        assert_eq!((e.class, e.record), (Class::Range, 3));
        // fewer records, more, a record cut short, a count past the end
        assert_eq!(t(&[ok, ok]), Class::Truncated);
        assert_eq!(t(&[ok, ok, ok, ok]), Class::Leftover);
        let mut b = raw_traces(&[ok, ok, (0, &[4], &[])]);
        b.pop();
        b.pop();
        assert_eq!(class_of(&with_traces(&b)), Class::Truncated);
        let b = raw_traces(&[(0, &[], &[]), ok, (0, &[], &[])]);
        let mut b2 = b.clone();
        b2[1] = 0x7f;
        assert_eq!(class_of(&with_traces(&b2)), Class::Truncated);
        // a non-minimal varint
        let mut b3 = raw_traces(&[ok, ok, ok]);
        b3[0] = 0x80;
        b3.insert(1, 0);
        assert_eq!(class_of(&with_traces(&b3)), Class::VarintNonMinimal);
    }

    #[test]
    fn traces_required_and_must_understand() {
        let s = sample().bodies();
        // without TRACES
        let none = assemble(
            &[
                (SEC_BINDING, MU, &s[0]),
                (SEC_PRODUCER, MU, &s[1]),
                (SEC_OUTCOMES, MU, &s[2]),
            ],
            COUNTS,
        );
        let e = Kompot::read(&none).unwrap_err();
        assert_eq!(
            (e.class, e.place),
            (Class::SectionMissing, Place::Directory)
        );
        assert!(e.message.contains("TRACES"), "{e}");
        // TRACES without must-understand does not match the table
        let unflagged = assemble(
            &[
                (SEC_BINDING, MU, &s[0]),
                (SEC_PRODUCER, MU, &s[1]),
                (SEC_OUTCOMES, MU, &s[2]),
                (SEC_TRACES, 0, &s[3]),
            ],
            COUNTS,
        );
        let e = Kompot::read(&unflagged).unwrap_err();
        assert_eq!((e.class, e.record), (Class::SectionFlags, 4));
        assert!(!e.declines());
    }

    #[test]
    fn outcomes_against_binding() {
        for o in [Outcome::Carried, Outcome::ToCheck] {
            let mut k = sample();
            k.outcomes[1] = o;
            let e = Kompot::read(&k.to_bytes()).unwrap_err();
            assert_eq!(
                (e.class, e.place, e.record),
                (Class::Outcome, Place::Section(SEC_OUTCOMES), 2)
            );
            k.binding.carried_from = [3; 32];
            assert!(Kompot::read(&k.to_bytes()).is_ok());
        }
        // an outcome error in OUTCOMES and a range error in TRACES:
        // OUTCOMES's is reported, wherever the sections lie
        let mut k = sample();
        k.outcomes[2] = Outcome::Carried;
        let [b0, b1, b2, _] = k.bodies();
        let tb = raw_traces(&[(0, &[], &[9]), (0, &[], &[]), (0, &[], &[])]);
        let f = assemble(
            &[
                (SEC_BINDING, MU, &b0),
                (SEC_PRODUCER, MU, &b1),
                (SEC_OUTCOMES, MU, &b2),
                (SEC_TRACES, MU, &tb),
            ],
            COUNTS,
        );
        assert_eq!(class_of(&f), Class::Outcome);
        let f = assemble(
            &[
                (SEC_TRACES, MU, &tb),
                (SEC_BINDING, MU, &b0),
                (SEC_PRODUCER, MU, &b1),
                (SEC_OUTCOMES, MU, &b2),
            ],
            COUNTS,
        );
        assert_eq!(class_of(&f), Class::Outcome);
        // without the outcome error, TRACES's
        let [b0, b1, b2, _] = sample().bodies();
        let f = assemble(
            &[
                (SEC_TRACES, MU, &tb),
                (SEC_BINDING, MU, &b0),
                (SEC_PRODUCER, MU, &b1),
                (SEC_OUTCOMES, MU, &b2),
            ],
            COUNTS,
        );
        assert_eq!(class_of(&f), Class::Range);
    }

    #[test]
    fn header_and_trailer() {
        let good = sample().to_bytes();
        let n = good.len();
        let bad = |f: &dyn Fn(&mut Vec<u8>)| {
            let mut b = good.clone();
            f(&mut b);
            class_of(&b)
        };
        assert_eq!(bad(&|b| b[0] = b'S'), Class::Magic);
        let mut susz_magic = good.clone();
        susz_magic[..8].copy_from_slice(&crate::format::MAGIC);
        assert_eq!(class_of(&susz_magic), Class::Magic);
        assert_eq!(bad(&|b| b[8] = 1), Class::Major);
        assert!(Kompot::read(&{
            let mut b = good.clone();
            b[8] = 1;
            b
        })
        .unwrap_err()
        .declines());
        assert_eq!(bad(&|b| b[10] = 1), Class::Reserved);
        assert_eq!(bad(&|b| b[12] = 1), Class::Reserved);
        assert_eq!(bad(&|b| b[n - 1] = b'X'), Class::EndMagic);
        assert_eq!(bad(&|b| b[n - 8] += 24), Class::TrailerLength);
        assert_eq!(bad(&|b| b[n - 8] = 1), Class::TrailerLength);
        assert_eq!(class_of(&good[..12]), Class::Truncated);
        assert_eq!(class_of(&good[..30]), Class::Truncated);
        // the counts' reserved field
        assert_eq!(class_of(&with(|_| {}, [5, 3, 9, 1])), Class::Reserved);
    }

    #[test]
    fn directory() {
        let good = sample().to_bytes();
        let bad = |f: &dyn Fn(&mut Vec<u8>)| {
            let mut b = good.clone();
            f(&mut b);
            class_of(&b)
        };
        let (e0, e1, e2) = (entry(&good, 0), entry(&good, 1), entry(&good, 2));
        assert_eq!(bad(&|b| b[e0 + 4] = 1), Class::Reserved);
        // BINDING and OUTCOMES without must-understand, reserved flag bits
        assert_eq!(bad(&|b| b[e0 + 2] = 0), Class::SectionFlags);
        assert_eq!(bad(&|b| b[e2 + 2] = 0), Class::SectionFlags);
        assert_eq!(bad(&|b| b[e1 + 2] = 3), Class::SectionFlags);
        assert_eq!(bad(&|b| b[e1] = 1), Class::SectionDuplicate);
        assert_eq!(bad(&|b| b[e0 + 8] = 17), Class::SectionTiling);
        assert_eq!(bad(&|b| b[e2 + 16] += 1), Class::SectionTiling);
        assert_eq!(bad(&|b| b[e2 + 16] -= 1), Class::SectionTiling);
        // OUTCOMES renamed to a reserved id (still must-understand):
        // OUTCOMES missing, found before the unknown section
        assert_eq!(bad(&|b| b[e2] = 7), Class::SectionMissing);
    }

    #[test]
    fn old_carry_declines_inductive_names() {
        let old = Framing {
            known_flags: |id| (1..=4).contains(&id).then_some(MU),
            ..FRAMING
        };
        let b = sample().to_bytes();
        let err = read::frame(&b, &old).unwrap_err();
        assert_eq!(err.class, Class::MustUnderstand);
        assert!(err.class.declines());
        let legacy = with(|_| {}, COUNTS);
        assert_eq!(Kompot::read(&legacy).unwrap(), sample());
    }

    #[test]
    fn unknown_sections() {
        let b = sample().bodies();
        let plus = |id: u16, flags: u16| {
            assemble(
                &[
                    (SEC_BINDING, MU, &b[0]),
                    (SEC_PRODUCER, MU, &b[1]),
                    (SEC_OUTCOMES, MU, &b[2]),
                    (SEC_TRACES, MU, &b[3]),
                    (id, flags, b"later"),
                ],
                COUNTS,
            )
        };
        assert_eq!(class_of(&plus(SEC_INDUCTIVE_NAMES, MU)), Class::Leftover);
        // ids 6 and up are reserved, as unknown Susz sections: skipped
        // without must-understand, declined with it, whatever the id
        for id in [6, 9, 0x8000, 0xffff] {
            assert_eq!(Kompot::read(&plus(id, 0)).unwrap(), sample());
            let e = Kompot::read(&plus(id, MU)).unwrap_err();
            assert_eq!(e.class, Class::MustUnderstand);
            assert!(e.declines());
        }
    }

    #[test]
    fn counts() {
        // fewer constants than declarations; names not above constants
        assert_eq!(class_of(&with(|_| {}, [2, 3, 9, 0])), Class::Counts);
        assert_eq!(class_of(&with(|_| {}, [5, 3, 5, 0])), Class::Counts);
        let mut few = sample();
        few.traces = vec![Trace::default(); 3];
        assert!(Kompot::read(&sections_of(&few, |_| {}, [3, 3, 4, 0])).is_ok());
        // more declarations than outcomes, far more, and fewer
        assert_eq!(class_of(&with(|_| {}, [5, 4, 9, 0])), Class::Truncated);
        assert_eq!(
            class_of(&with(|_| {}, [5000, 4000, 9000, 0])),
            Class::Truncated
        );
        let e = Kompot::read(&with(|_| {}, [5, 2, 9, 0])).unwrap_err();
        assert_eq!(
            (e.class, e.place),
            (Class::Leftover, Place::Section(SEC_OUTCOMES))
        );
        // against the Susz file
        let k = sample();
        assert!(k.check_counts(&k.counts).is_ok());
        let mut other = k.counts;
        other.consts += 1;
        assert_eq!(k.check_counts(&other).unwrap_err().class, Class::Counts);
    }

    #[test]
    fn binding() {
        let k = sample();
        assert!(k.check_sha256(&[7; 32]).is_ok());
        assert_eq!(k.check_sha256(&[8; 32]).unwrap_err().class, Class::Binding);
        // the streaming hash is SHA-256 of the bytes, across buffers
        let big: Vec<u8> = (0..(3 << 20) + 17)
            .map(|i| (i * 7 + i / 991) as u8)
            .collect();
        assert_eq!(sha256_reader(&big[..]).unwrap(), sha256(&big));
        assert_eq!(
            crate::digest::hex(&sha256_reader(&b""[..]).unwrap()),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
    }

    #[test]
    fn binding_fields() {
        assert_eq!(
            class_of(&with(
                |b| {
                    b[0].pop();
                },
                COUNTS
            )),
            Class::Truncated
        );
        assert_eq!(class_of(&with(|b| b[0].push(0), COUNTS)), Class::Leftover);
    }

    #[test]
    fn producer_fields() {
        let p = |f: &dyn Fn(&mut Vec<u8>)| class_of(&with(|b| f(&mut b[1]), COUNTS));
        // kernel: not UTF-8, longer than the section
        assert_eq!(p(&|b| b[1] = 0xff), Class::Utf8);
        assert_eq!(p(&|b| b[0] = 0x7f), Class::Truncated);
        // kernel's length as a non-minimal varint (0x87 0x00 for 7)
        assert_eq!(
            p(&|b| {
                b[0] = 0x87;
                b.insert(1, 0x00);
            }),
            Class::VarintNonMinimal
        );
        // workers past 2^64
        assert_eq!(
            p(&|b| {
                b.splice(
                    SETTINGS + 15..SETTINGS + 16,
                    [0xff; 9].into_iter().chain([0x02]),
                );
            }),
            Class::VarintOverflow
        );
        // flags: bit 0 only
        assert_eq!(p(&|b| b[PFLAGS] = 2), Class::Flags);
        assert_eq!(p(&|b| b[PFLAGS] = 3), Class::Flags);
        // builtins: a count that cannot fit, a component tag, a component
        // count that cannot fit
        assert_eq!(p(&|b| b[BUILTINS] = 0x7f), Class::Truncated);
        assert_eq!(
            p(&|b| {
                assert_eq!(b[BUILTINS + 2], 0);
                b[BUILTINS + 2] = 2;
            }),
            Class::Enum
        );
        assert_eq!(p(&|b| b[BUILTINS + 1] = 0x7f), Class::Truncated);
        // a byte left over, a byte missing
        assert_eq!(p(&|b| b.push(0)), Class::Leftover);
        assert_eq!(
            p(&|b| {
                b.pop();
            }),
            Class::Truncated
        );
        // the error names the builtin
        let e = Kompot::read(&with(|b| b[1][BUILTINS + 2] = 2, COUNTS)).unwrap_err();
        assert_eq!((e.place, e.record), (Place::Section(SEC_PRODUCER), 1));
        // a builtin twice, an anonymous one
        let mut k = sample();
        k.producer.builtins.push(name(&["Nat", "succ"]));
        let f = sections_of(&k, |_| {}, COUNTS);
        let e = Kompot::read(&f).unwrap_err();
        assert_eq!((e.class, e.record), (Class::DuplicateName, 4));
        let mut k = sample();
        k.producer.builtins.insert(1, vec![]);
        let f = sections_of(&k, |_| {}, COUNTS);
        let e = Kompot::read(&f).unwrap_err();
        assert_eq!((e.class, e.record), (Class::AnonymousName, 2));
        // the same string and number components are different names
        let mut k = sample();
        k.producer
            .builtins
            .push(vec![Component::Str("x".into()), Component::Str("3".into())]);
        assert!(Kompot::read(&k.to_bytes()).is_ok());
    }

    #[test]
    fn outcomes_fields() {
        let c = |f: &dyn Fn(&mut Vec<u8>)| class_of(&with(|b| f(&mut b[2]), COUNTS));
        // 7 and up are not outcomes
        assert_eq!(c(&|b| b[0] = 7), Class::Enum);
        assert_eq!(c(&|b| b[2] = 0xff), Class::Enum);
        // a byte missing, a byte left over
        assert_eq!(
            c(&|b| {
                b.pop();
            }),
            Class::Truncated
        );
        assert_eq!(c(&|b| b.push(0)), Class::Leftover);
        // the error names the declaration
        let e = Kompot::read(&with(|b| b[2][1] = 9, COUNTS)).unwrap_err();
        assert_eq!(
            (e.class, e.place, e.record),
            (Class::Enum, Place::Section(SEC_OUTCOMES), 2)
        );
        // every byte 0-4 is read back as that outcome
        for o in 0..5u8 {
            let k = Kompot::read(&with(|b| b[2] = vec![o; 3], COUNTS)).unwrap();
            assert!(k.outcomes.iter().all(|x| *x as u8 == o));
        }
    }

    #[test]
    fn names_display() {
        assert_eq!(dotted(&name(&["Nat", "succ"])), "Nat.succ");
        assert_eq!(
            dotted(&[Component::Str("a".into()), Component::Num(2)]),
            "a.2"
        );
        assert_eq!(dotted(&[]), "[anonymous]");
    }
}
