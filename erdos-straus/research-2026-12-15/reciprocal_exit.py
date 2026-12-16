"""Check sharpness, the two orientations and the Y tests. No prime-tuple assumption."""
from math import gcd
from common_prime import cert, divs
from monotone_seed import check
from thirteen_levels import residues


def split(p, D, t):
    m = 4*D*t
    return any((p-1)*k % m == 0 for k in (p-2, 2*p-1))


def direct(p, t, u, a, b, T, reverse=False):
    cert(p)
    v = t//u
    assert p % 24 == 1 and u*v == t and (p-1) % (4*v) == 0
    assert (2*p-1 if reverse else p-2) % (5*u) == 0
    h, j = 4*v*a-1, 4*v*b-1
    f, Q = (j,h) if reverse else (h,j)
    assert a+2*b == 5*u and v*T == a+b and T == 4*a*b-5*u*u
    z, w = u, 2*a-u
    for _ in range(8):
        assert 8*z*w-z*z-w*w == 2*T and (z+2*w) % T == 0
        z, w = w, 8*w-z
    assert f*Q == 1+20*t*t and (p+f) % (20*t) == 0
    print('direct p,t,T,f,Q,denominators', p,t,T,f,Q,check(p,f,Q))


def other(p, t, expected, factors):
    cert(p)
    assert p % 24 == 1 and split(p,13,t)
    m = 52*t
    X, J = 1+m*t, p*p+m*t
    G = gcd(X,J)
    assert all((f+p) % m for f in divs(X))
    r,s = factors
    cert(r)
    cert(s)
    assert J == G*r*s
    tests = {r*d for d in divs(G) if (r*d+p) % m == 0}
    full = {f for f in divs(J) if (f+p) % m == 0}
    assert full == (tests | {J//f for f in tests}) == set(expected)
    print('Y p,t,G,r,s,all f', p,t,G,r,s,sorted(full))
    for f in sorted(full):
        N = (p+f)//4
        H, rem = divmod(N*N,13*t*t)
        Q, rem2 = divmod(4*H+1,f)
        assert rem == rem2 == 0
        print('  Q,denominators', Q,check(p,f,Q))


if __name__ == '__main__':
    residues(2)
    residues(pow(2,-1,13**4))
    direct(97,1,1,1,2,3)
    direct(73,1,1,1,2,3,True)
    direct(577,10,5,3,11,7)
    other(241,2,[],(7,757))
    other(2113,2,[71,62887],(71,5717))
    other(1489,4,[383,5791],(383,5791))
