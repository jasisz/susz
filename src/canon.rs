//! Names made canonical: two name records with the same prefix (canonical)
//! and the same component get the same canonical id. String components are
//! kept as (offset, length) into a byte source the caller owns (the packer's
//! stream, the reader's file).

/// Canonical id of the anonymous name.
pub const ANON: u32 = 0;
/// A string component must be shorter than this many bytes: its length is
/// kept in a u32, and the two top values mark numeric components and the
/// anonymous name.
pub const MAX_COMPONENT: u64 = u32::MAX as u64 - 1;
const NUM: u32 = u32::MAX;

pub struct Canon {
    slots: Vec<u32>,
    mask: usize,
    hash: Vec<u32>,
    // Adjacent mode omits id from the hash table when pre[id] == id - 1.
    // After the anonymous sentinel, hash holds only the hashes of
    // indexed names, in canonical id order, for resizing.
    adjacent: bool,
    /// Canonical prefix of each canonical name (`u32::MAX` for the anonymous name).
    pub pre: Vec<u32>,
    /// String component: offset of its bytes in the source; numeric: the number.
    pub off: Vec<u64>,
    /// String component: its length; numeric: `u32::MAX`.
    pub len: Vec<u32>,
}

#[inline(always)]
fn mix(h: u64, x: u64) -> u64 {
    (h.rotate_left(5) ^ x).wrapping_mul(0x517c_c1b7_2722_0a95)
}

#[inline(always)]
fn hash_str(pre: u32, s: &[u8]) -> u32 {
    let mut h = mix(0x9e37_79b9, pre as u64);
    let mut c = s.chunks_exact(8);
    for w in &mut c {
        h = mix(h, u64::from_le_bytes(w.try_into().unwrap()));
    }
    h = mix(h, tail(s, c.remainder()) ^ ((s.len() as u64) << 56));
    (h >> 32) as u32
}

/// The last `r.len() % 8` bytes of `s` as a little-endian word, zero above
/// them, without a copy: overlapping loads.
#[inline(always)]
fn tail(s: &[u8], r: &[u8]) -> u64 {
    let n = r.len();
    if n == 0 {
        0
    } else if s.len() >= 8 {
        u64::from_le_bytes(s[s.len() - 8..].try_into().unwrap()) >> (8 * (8 - n))
    } else if n >= 4 {
        let lo = u32::from_le_bytes(r[..4].try_into().unwrap()) as u64;
        let hi = u32::from_le_bytes(r[n - 4..].try_into().unwrap()) as u64;
        lo | hi << (8 * (n - 4))
    } else {
        r[0] as u64 | (r[n / 2] as u64) << (8 * (n / 2)) | (r[n - 1] as u64) << (8 * (n - 1))
    }
}

fn hash_num(pre: u32, k: u64) -> u32 {
    let h = mix(mix(0x1234_5678, pre as u64), k);
    ((h >> 32) as u32) ^ 0x8000_0001
}

/// A component of a canonical name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Part<'a> {
    Str(&'a [u8]),
    Num(u64),
}

impl Default for Canon {
    fn default() -> Self {
        Self::new()
    }
}

impl Canon {
    pub fn new() -> Canon {
        Self::allocated(1 << 16, 1, 1, false)
    }
    /// Frees the tables, their pages first (see `pack::give_back`).
    pub(crate) fn give_back(self) {
        crate::pack::give_back(self.slots);
        crate::pack::give_back(self.hash);
        crate::pack::give_back(self.pre);
        crate::pack::give_back(self.off);
        crate::pack::give_back(self.len);
    }
    /// A table with room for `n` names, so that it does not grow before.
    pub fn with_capacity(n: usize) -> Canon {
        let slots = (2 * n + 2).next_power_of_two().max(1 << 16);
        Self::allocated(slots, n + 1, n + 1, false)
    }

    // The counts in a Susz file are just hints.
    pub(crate) fn reader(n: usize) -> Canon {
        Self::adjacent(n.clamp(1, 1 << 22))
    }

    // Roughly half of Mathlib's canonical names immediately follow
    // their prefix, so start with half as many hash entries.
    pub(crate) fn adjacent(n: usize) -> Canon {
        let slots = n.next_power_of_two().max(1 << 16);
        Self::allocated(slots, n, n / 2 + 1, true)
    }

    fn allocated(slots: usize, names: usize, hashes: usize, adjacent: bool) -> Canon {
        let mut c = Canon {
            slots: vec![0; slots],
            adjacent,
            mask: slots - 1,
            hash: Vec::with_capacity(hashes),
            pre: Vec::with_capacity(names),
            off: Vec::with_capacity(names),
            len: Vec::with_capacity(names),
        };
        c.hash.push(0);
        c.pre.push(u32::MAX);
        c.off.push(0);
        c.len.push(u32::MAX - 1);
        c
    }
    pub fn count(&self) -> usize {
        self.pre.len()
    }
    fn grow(&mut self) {
        let n = self.slots.len() * 2;
        self.slots = vec![0; n];
        self.mask = n - 1;
        let mut hashes = self.hash.iter().skip(1);
        for id in 1..self.pre.len() {
            if self.adjacent && self.pre[id] == (id - 1) as u32 {
                continue;
            }
            let mut i = *hashes.next().unwrap() as usize & self.mask;
            while self.slots[i] != 0 {
                i = (i + 1) & self.mask;
            }
            self.slots[i] = id as u32;
        }
    }
    /// The canonical id of a string-component name; `src[off..off+len]` holds
    /// the component, and stays there for the life of the table.
    #[inline(always)]
    pub fn str_id(&mut self, src: &[u8], pre: u32, off: u64, len: u32) -> u32 {
        if self.adjacent {
            return self.read_id(src, pre, off, len);
        }
        let s = &src[off as usize..off as usize + len as usize];
        let h = hash_str(pre, s);
        let mut i = h as usize & self.mask;
        loop {
            let id = self.slots[i];
            if id == 0 {
                break;
            }
            let k = id as usize;
            if self.hash[k] == h && self.pre[k] == pre && self.len[k] == len {
                let o = self.off[k] as usize;
                if &src[o..o + len as usize] == s {
                    return id;
                }
            }
            i = (i + 1) & self.mask;
        }
        self.insert(i, h, pre, off, len)
    }
    /// The canonical id of a numeric-component name.
    pub fn num_id(&mut self, pre: u32, k: u64) -> u32 {
        if self.adjacent {
            return self.read_id(&[], pre, k, NUM);
        }
        let h = hash_num(pre, k);
        let mut i = h as usize & self.mask;
        loop {
            let id = self.slots[i];
            if id == 0 {
                break;
            }
            let x = id as usize;
            if self.hash[x] == h && self.pre[x] == pre && self.len[x] == NUM && self.off[x] == k {
                return id;
            }
            i = (i + 1) & self.mask;
        }
        self.insert(i, h, pre, k, NUM)
    }
    #[inline(always)]
    fn read_id(&mut self, src: &[u8], pre: u32, off: u64, len: u32) -> u32 {
        // The last name cannot have a child yet. The child we append
        // now will always be reachable as pre + 1, even after a resize.
        if pre as usize == self.pre.len() - 1 {
            self.pre.push(pre);
            self.len.push(len);
            self.off.push(off);
            return pre + 1;
        }
        let part = if len == NUM {
            Part::Num(off)
        } else {
            Part::Str(&src[off as usize..off as usize + len as usize])
        };
        match self.lookup(src, pre, part) {
            Ok(id) => id,
            Err((slot, h)) => self.insert(slot, h, pre, off, len),
        }
    }

    // A hit, or the vacant slot and the hash to store on insertion.
    #[inline(always)]
    fn lookup(&self, src: &[u8], pre: u32, part: Part) -> Result<u32, (usize, u32)> {
        let same = |k: usize| {
            self.pre[k] == pre
                && match part {
                    Part::Num(n) => self.len[k] == NUM && self.off[k] == n,
                    Part::Str(s) => {
                        self.len[k] as usize == s.len() && {
                            let o = self.off[k] as usize;
                            &src[o..o + s.len()] == s
                        }
                    }
                }
        };
        // Adjacent ids alone are not evidence of a match. Check both
        // the canonical prefix and the complete component, as in slots.
        if self.adjacent && (pre as usize) < self.pre.len() - 1 && same(pre as usize + 1) {
            return Ok(pre + 1);
        }
        let h = match part {
            Part::Num(k) => hash_num(pre, k),
            Part::Str(s) => hash_str(pre, s),
        };
        let mut i = h as usize & self.mask;
        loop {
            let id = self.slots[i];
            if id == 0 {
                return Err((i, h));
            }
            if (self.adjacent || self.hash[id as usize] == h) && same(id as usize) {
                return Ok(id);
            }
            i = (i + 1) & self.mask;
        }
    }
    fn insert(&mut self, slot: usize, h: u32, pre: u32, off: u64, len: u32) -> u32 {
        let id = self.pre.len() as u32;
        self.slots[slot] = id;
        self.hash.push(h);
        self.pre.push(pre);
        self.off.push(off);
        self.len.push(len);
        if self.hash.len() * 2 > self.slots.len() {
            self.grow();
        }
        id
    }
    /// The canonical id of the name with canonical prefix `pre` and
    /// component `part`, if the table holds it. Nothing is added.
    pub fn find(&self, src: &[u8], pre: u32, part: Part) -> Option<u32> {
        if matches!(part, Part::Str(s) if s.len() as u64 >= MAX_COMPONENT) {
            return None;
        }
        self.lookup(src, pre, part).ok()
    }
    /// The canonical id of the name whose INDEX key is `key`, if the table
    /// holds it. A malformed key (an unknown component tag, a varint that is
    /// not minimal, a component cut short), and the empty key, give `None`.
    pub fn find_key(&self, src: &[u8], key: &[u8]) -> Option<u32> {
        if key.is_empty() {
            return None;
        }
        let mut c = ANON;
        let mut p = 0usize;
        while p < key.len() {
            let t = key[p];
            p += 1;
            let v = crate::format::get_varint(key, &mut p, key.len()).ok()?;
            let part = match t {
                1 => {
                    if v > (key.len() - p) as u64 {
                        return None;
                    }
                    let s = &key[p..p + v as usize];
                    p += v as usize;
                    Part::Str(s)
                }
                2 => Part::Num(v),
                _ => return None,
            };
            c = self.find(src, c, part)?;
        }
        Some(c)
    }
    /// The component of canonical name `c` (not the anonymous name).
    pub fn part<'a>(&self, src: &'a [u8], c: u32) -> Part<'a> {
        let k = c as usize;
        if self.len[k] == NUM {
            Part::Num(self.off[k])
        } else {
            let o = self.off[k] as usize;
            Part::Str(&src[o..o + self.len[k] as usize])
        }
    }
    /// Appends the INDEX key of canonical name `c` (spec 6a.1): its
    /// components root first, `01 len bytes` or `02 value`.
    pub fn key(&self, src: &[u8], c: u32, out: &mut Vec<u8>) {
        let mut chain: Vec<u32> = Vec::new();
        let mut x = c;
        while x != ANON {
            chain.push(x);
            x = self.pre[x as usize];
        }
        for &x in chain.iter().rev() {
            self.key_part(src, x, out);
        }
    }
    /// Appends the last component of canonical name `c` as it is in its
    /// INDEX key: `01 len bytes` or `02 value`.
    pub fn key_part(&self, src: &[u8], c: u32, out: &mut Vec<u8>) {
        match self.part(src, c) {
            Part::Str(s) => {
                out.push(1);
                crate::format::put_varint(out, s.len() as u64);
                out.extend_from_slice(s);
            }
            Part::Num(k) => {
                out.push(2);
                crate::format::put_varint(out, k);
            }
        }
    }
    /// The dotted form of canonical name `c`, for messages.
    pub fn display(&self, src: &[u8], c: u32) -> String {
        let mut chain: Vec<u32> = Vec::new();
        let mut x = c;
        while x != ANON {
            chain.push(x);
            x = self.pre[x as usize];
        }
        if chain.is_empty() {
            return "[anonymous]".into();
        }
        let mut s = String::new();
        for (i, &x) in chain.iter().rev().enumerate() {
            if i > 0 {
                s.push('.');
            }
            match self.part(src, x) {
                Part::Str(b) => s.push_str(&String::from_utf8_lossy(b)),
                Part::Num(k) => s.push_str(&k.to_string()),
            }
        }
        s
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn adjacent_children_match_the_full_table() {
        // Tiny initial sizes force several resizes. Mix children next to
        // their prefix with siblings, repeated components at other offsets
        // and a first child separated from its prefix.
        let mut a = Canon::new();
        let mut b = Canon::allocated(4, 1, 1, true);
        let src = b"xyx1";
        for table in [&mut a, &mut b] {
            assert_eq!(table.str_id(src, 0, 0, 1), 1);
            assert_eq!(table.num_id(1, u64::MAX), 2);
            assert_eq!(table.str_id(src, 0, 2, 1), 1);
            assert_eq!(table.num_id(1, u64::MAX), 2);
            assert_eq!(table.str_id(src, 0, 1, 1), 3);
            assert_eq!(table.str_id(src, 2, 3, 1), 4);
            assert_eq!(table.num_id(2, 1), 5);
            assert_eq!(table.str_id(src, 2, 3, 1), 4);
            assert_eq!(table.str_id(src, 3, 0, 0), 6);
            assert_eq!(table.find(src, u32::MAX, Part::Num(0)), None);
            assert_eq!(table.find(src, 2, Part::Str(b"y")), None);
            assert_eq!(table.find(src, 0, Part::Num(1)), None);
        }
        // Only the two children following their prefix bypass the hash.
        assert_eq!(b.hash.len() + 2, a.hash.len());
        for i in 0..1000 {
            let p = if i % 2 == 0 { 0 } else { a.count() as u32 - 1 };
            assert_eq!(a.num_id(p, i), b.num_id(p, i));
        }
        assert_eq!(b.pre, a.pre);
        assert_eq!(b.off, a.off);
        assert_eq!(b.len, a.len);
        for id in 1..a.count() as u32 {
            let p = a.pre[id as usize];
            let part = a.part(src, id);
            assert_eq!(b.find(src, p, part), Some(id));
            let mut key = Vec::new();
            a.key(src, id, &mut key);
            assert_eq!(b.find_key(src, &key), Some(id));
        }
    }

    // tail gives the remainder zero-padded, as a copy into a zeroed word
    #[test]
    fn tail_is_the_padded_remainder() {
        let b: Vec<u8> = (1..=40).collect();
        for len in 0..40 {
            let s = &b[..len];
            let r = s.chunks_exact(8).remainder();
            let mut t = [0u8; 8];
            t[..r.len()].copy_from_slice(r);
            assert_eq!(tail(s, r), u64::from_le_bytes(t), "length {len}");
        }
    }
}
