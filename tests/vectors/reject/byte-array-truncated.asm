# Susz 1 test vector: a byte array runs past MAIN.
section BYTEARRAY
section MAIN
1 0 s:"A"               # name 1: A
8 0                     # expr 0: Prop
18 0 1 0 1 0            # decl 0: axiom A : Prop
20 0
! 20 4 x:00ff00
counts 2 1 3 1
