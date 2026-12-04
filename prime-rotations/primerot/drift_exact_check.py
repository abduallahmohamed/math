#!/usr/bin/env python3
"""Validates the double-precision drift reference with exact big-integer arithmetic.
Reads build/drift_n1000.txt (written by `altreps drift`: the first 1000 Q1.30 factors of
chain 0, the fixed-point result XF and the double reference XR after 1000 steps),
computes the exact product of the factors (rationals with denominator 2^(30*1000)) and
prints the errors of XR and XF against it."""
from fractions import Fraction
F, XF, XR = [], None, None
for l in open("build/drift_n1000.txt"):
    t = l.split()
    if t[0] == "F": F.append(tuple(int(x) for x in t[1:]))
    elif t[0] == "XF": XF = [int(x) for x in t[1:]]
    elif t[0] == "XR": XR = [float(x) for x in t[1:]]
def qmul(p, q):
    a1, b1, c1, d1 = p; a2, b2, c2, d2 = q
    return (a1*a2-b1*b2-c1*c2-d1*d2, a1*b2+b1*a2+c1*d2-d1*c2, a1*c2-b1*d2+c1*a2+d1*b2, a1*d2+b1*c2-c1*b2+d1*a2)
P = (1 << 30, 0, 0, 0); den = 1 << 30          # start = (1,0,0,0) in the same scaling
for f in F: P = qmul(P, f); den <<= 30
exact = [Fraction(x, den) for x in P]
er = max(abs(Fraction(x) - e) for x, e in zip(XR, exact))
ef = max(abs(Fraction(x, 1 << 30) - e) for x, e in zip(XF, exact))
print(f"n={len(F)}: exact product has {P[0].bit_length()} -bit numerators")
print(f"  double reference max component error vs exact: {float(er):.3e}")
print(f"  Q1.30 fixed-point max component error vs exact: {float(ef):.3e}")
