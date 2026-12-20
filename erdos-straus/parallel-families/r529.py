"""Run with python3 -B r529.py. Exhaust the modulo 71 obstruction and check controls."""
from fractions import Fraction
from math import prod
from pathlib import Path
from itertools import product
import re
import os
import sys

q = 71
D = {i for i in range(1, 901) if 900 % i == 0}
A = {-pow(4*i, -1, q) % q for i in D}
B = {-30*pow(i, -1, q) % q for i in D}
neg = {i for i in range(1, q) if pow(i, 35, q) == 70}
assert neg - A - B == {46, 67}
lean = Path(__file__).with_name("At71.lean").read_text()
covered = {int(r) for r in re.findall(r"p%71=([0-9]+)", lean)}
squares = {r*r % q for r in range(q)}
assert len(covered) == 34 and covered == set(range(q)) - squares - {17}
assert 529 % 120 == 289 % 120 == 49

def missing(L):
    return all(prod(r**i for r,i in zip(L, ex)) % q not in A and
               prod(pow(r,i-1,q) for r,i in zip(L, ex)) % q not in B
               for ex in product(range(3), repeat=len(L)))

def extend(S):
    return {tuple(sorted(L+(r,))) for L in S for r in range(2, q) if missing(L+(r,))}

S = {(46,), (67,)}
assert all(map(missing, S))
assert (T := extend(S)) == {(3,46), (46,46), (46,67)}
assert (U := extend(T)) == {(3,46,46)}
assert not extend(U)
print([(L, 120*prod(L)%71) for L in sorted(S|T|U)])
os.chdir(Path(__file__).resolve().parents[1] / 'research-2026-12-15')
sys.path.insert(0, os.getcwd())
from six_certificate import solve
from shared13 import cert
from sympy import divisors, factorint

def verify(p, x, y, ordinary):
    cert(p)
    assert p % 840 == 529 and solve(p) is None
    n = (p+71)//4
    assert n % (x*y) == (x+y) % 71 == 0
    c, d = (x+y)//71, n//(x*y)
    triple = n, p*x*c*d, p*y*c*d
    assert sum(Fraction(1,a) for a in triple) == Fraction(4,p)
    assert any((4*h+1)%71 == 0 for h in divisors(n*n)) == ordinary
    print(p, p%71, factorint(n//30), triple)
verify(62704849, 1, (62704849+71)//8, False)
verify(4679653969, 1, (4679653969+71)//5660, True)
