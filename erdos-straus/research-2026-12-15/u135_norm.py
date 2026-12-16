"""Replay the two norm obstructions and a positive proper-divisor lift.

Take U=t²r, Q=71r, v=8t and p=v²Q−135. On the branch Q=3 mod 4,
4M_Q=(vQ−1)²+(2v−135)Q. For odd prime z|M_Q, quadratic reciprocity
gives (z/Q)=(-Q/z), which equals (2v−135/z) unless z divides 2v−135.
In that case vQ=1 mod z, hence (-Q/z)=(-2·135/z). Also 2|M_Q implies
Q=7 mod 8 as p=1 mod 8. A hit requires a negative Jacobi symbol.
"""
from math import prod, gcd
from sympy import jacobi_symbol
from shared13 import cert, ff
from least43gap import info, check, step


def miss(q, W):
    factors = ff(W)
    assert prod(factors) == W and gcd(q, W) == 1
    support = {1}
    for z in factors:
        support = {s*pow(z, j, q) % q for s in support for j in (0, 1, 2)}
    assert -pow(4, -1, q) % q not in support
    return len(support)


def branch(t, r):
    U = t*t*r
    v, Q = 8*t, 71*r
    p = v*v*Q - 135
    assert p == 4544*U-135
    V = (p+71)//384
    assert 6*V == 71*U-1
    assert (p%256, p%71, p%5, Q%4) == (57, 7, 1, 3)
    assert p%27 in (4, 7)
    for z in [p, t, r, V]:
        cert(z)
    M71 = (71*p+1)//4
    assert any(pow(z, 35, 71) == 70 for z in ff(M71))
    sizes = [miss(71, (p+71)//4), miss(71, M71), miss(135, (p+135)//4)]
    print('p', p, 'w', p%27, 't', t, 'r', r, 'Q', Q, 'three misses', sizes)
    M = (p*Q+1)//4
    assert 4*M == (v*Q-1)**2+(2*v-135)*Q
    return p, v, Q, M


cert(397)
assert pow(-270, 198, 397) == 1
for r, q0 in [(4229129, 34191), (41335649, 81358991)]:
    p, v, Q, M = branch(9859, r)
    assert 2*v-135 == 397**2
    assert all(jacobi_symbol(z, Q) == 1 for z in ff(M))
    assert jacobi_symbol(-pow(4, -1, Q), Q) == -1
    check(p, 3, q0)
    print('Q miss size', miss(Q, M), 'earlier hit', 3, q0)

# For f=15, 60N_15 = v²(4H+1)−1800. Thus H|N_15 iff H|v²−1800.
p, v, Q, M = branch(104875026211, 149)
H = (15*Q-1)//4
assert H == 39671 and gcd(H, 60) == 1
cert(H)
assert (v*v-1800) % H == 0
assert ((p+15)//4) % H == M % H == 0
assert jacobi_symbol(H, Q) == -1
start = (15+4*H, Q+4*H)
assert info(p, *start)[3] > 0
assert step(p, start, H, 1) == (15, Q)
check(p, 15, Q)
print('Q hit via', start, 'to', (15, Q), 'step prime', H)
