"""Finite part of the forced-r obstruction. Run with assertions enabled.
See initial-condition.md for the derivation and the z=0 case.
"""
from math import isqrt
from shared13 import cert
from monotone_seed import check, info, step


def divisors(n):
    assert n > 0
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            yield d
            if d*d < n:
                yield n//d


def candidates(u):
    v = pow(-4*u, -1, 23)
    assert v >= 16
    counts = [0, 0, 0, 0]
    survivors = []
    for z in range(-22, 828):
        if not z:
            continue
        square = (138+z)**2
        for D in divisors(square):
            if (4*v*D-z) % 23:
                continue
            for m in divisors(3312 + 23*(square//D)):
                counts[0] += 1
                k, rem = divmod(828-m*D, z)
                if rem or k <= 0:
                    continue
                counts[1] += 1
                w, rem = divmod(23*k+276+z, 4*D)
                if rem or w % 23 != v:
                    continue
                counts[2] += 1
                r, rem = divmod(23*w+k, m)
                if rem or r < 37 or r % 23 != u:
                    continue
                counts[3] += 1
                survivors.append((z, D, m, k, w, r))
    print('r mod 23', u, 'counts', counts, 'survivors', survivors)
    return survivors


if __name__ == '__main__':
    assert 23*16+54*37 < 4*37*16
    assert {n % 23 for n in divisors(36)}.isdisjoint({11, 16})
    assert {m for m in range(23) if (14*m*m+12*m-4)%23 == 0} == {16}
    assert not candidates(14)
    # Positive control for the enumerator only. Composite r, changed residue.
    assert candidates(2) == [(100, 7, 4, 8, 20, 117)]
    assert check(24*117-23, 23+4*117*8, (4*117*20+1)//23)
    # Actual prime inputs in the two CRT lifts. The displayed exits drop r.
    for p, a, G, d, Q, b in [
        (11947882035227329, 5081766147649, 7983155260080, 3, 9015, 6761),
        (232308153506086849, 102116456139889, 231511502542320, 7, 51, 89)
    ]:
        r = (p+23)//24
        U = (2*p+3)//77
        assert p%G == a and p%840 == 289 and p == 24*r-23 and r%23 == 14
        assert 2*p+3 == 77*U and U%24 == 1
        for prime in (p, r, U, b):
            cert(prime)
        assert info(p, d, Q)[1] % r and info(p, d, Q)[2] == b
        start = d+4*b, Q+4*b
        assert info(p, *start)[3] and step(p, start, b, 1) == (d, Q)
        print('p,r,U', p, r, U, 'move', start, 'to', (d, Q), 'denominators', check(p, d, Q))

    # U-source proof. Verify the two degenerate equations and both lifts.
    assert [(a,77//a) for a in divisors(77)
            if a%4 == 3 and (77//a)%12 == 7] == [(11,7)]
    zero_z = [(u,(3+5929//u)//2) for u in divisors(5929)
              if (3+5929//u)%8 == 6]
    assert sorted(zero_z) == [(11,271),(539,7)]
    assert all((7*a-u-154)%12 for u,a in zero_z)
    assert 3*(17786+154)+5929 < 8*7470
    assert 2*17786+3*7470 < 60000 and 17787*3+1300+9 < 60000
    for U in (310334598317593,6033978013145113):
        p = (77*U-3)//2
        Q = (7*U+2)//3
        assert U%48 == 25 and Q%16 == 11 and (11*Q-1)%16 == 8
        assert info(p,11,Q)[3] != 0
    # The condition modulo 16 matters. With U=1 mod 48 this row works.
    U = 97
    cert(U)
    p, Q = (77*U-3)//2, (7*U+2)//3
    assert info(p,11,Q)[1]%U == 0
    print('U control',U,'p',p,'Q',Q,'denominators',check(p,11,Q))

    # A pointwise stop for the proposal to force a nonsquare at M_23.
    ns = {i for i in range(1,23) if pow(i,11,23)==22}
    assert {-pow(4*h,-1,23)%23 for h in divisors(78**2)} == ns
    p = 5081766147649 + 3845*7983155260080
    r, U, R = (p+23)//24, (2*p+3)//77, (23*p+1)//312
    for x in (p, r, U, R, 113):
        cert(x)
    assert (24*r-23, 77*U, 312*R) == (p, 2*p+3, 23*p+1)
    assert r%23 == 14 and U%48 == 25 and U>60000 and R%23 == 16
    assert not any((4*h*R**j+1)%23 == 0 for h in divisors(78**2) for j in range(3))
    assert info(p,455,603)[3] and step(p,(455,603),113,1) == (3,151)
    print('M23 stop',p,r,U,R,'exit',check(p,3,151))

    # Eight linear forms after removing the exact forced contents.
    from math import gcd
    from itertools import combinations
    a, G = 5081766147649, 7983155260080
    def forms(x):
        return (x, (x+23)//24, (2*x+3)//77, (23*x+1)//312,
                (x+3)//4, (3*x+1)//196, (x+7)//88, (7*x+1)//8)
    assert gcd((3*a+1)//4,3*G//4) == 49
    assert gcd((a+7)//8,G//8) == 11
    assert all(G%d == 0 for d in (24,77,312,4,196,88,8))
    lines = [(x,y-x) for x,y in zip(forms(a),forms(a+G))]
    assert all(gcd(x,y)==1 for x,y in lines)
    assert all(x*t!=y*s for (x,y),(s,t) in combinations(lines,2))
    for q in (2,3,5,7):
        good = [i for i in range(q) if all((x+i*y)%q for x,y in lines)]
        assert good
        print('admissible indices mod',q,good)
    for (x,y),q in zip(lines[3:],(23,3,3,7,7)):
        assert y%q==0 and pow(x,q//2,q)==1
    assert all(pow(x,q//2,q)==1 for x,q in [(7,3),(2,7),(11,7)])
