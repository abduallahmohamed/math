"""Replay the square-branch negative control and six local constructions."""
from fractions import Fraction
from math import gcd, lcm, prod
from sympy import divisors, factorint, isprime, jacobi_symbol, primerange

ROWS = (11, 13, 17, 19, 23, 31, 47, 59)
ROOTS = {1: 1009, 121: 1019, 169: 1063, 289: 1033, 361: 1031, 529: 1013}


def control():
    p = 440277049
    assert isprime(p) and p % 840 == 289
    assert all(pow(p, (q - 1) // 2, q) == 1 for q in ROWS)
    shared = divisors(p*p - 1)
    for v in range(1, 12, 2):
        labels = tests = 0
        wins = []
        for u in shared:
            f = u*v
            if f % 4 != 3 or gcd(f, p*p - 1) != u:
                continue
            labels += 1
            n = (p+f)//4
            hs = divisors(n*n)
            tests += len(hs)
            for h in hs:
                q, rem = divmod(4*h+1, f)
                if rem:
                    continue
                m = (p*q+1)//4
                assert q % 4 == 3 and n*m % h == 0
                assert sum(Fraction(1, x) for x in (n, n*m//h, p*m)) == Fraction(4,p)
                wins.append((f,q))
        assert wins == ([(495,348402738687)] if v == 11 else [])
        print('v, labels, H tests, hits', v, labels, tests, wins)


def local(family, root, bound=11):
    assert isprime(root) and root*root % 840 == family
    b = root*root
    labels = {f for v in range(1,bound+1) for f in divisors(v*(b*b-1)) if f%4 == 3}
    offsets = labels | {-1,1}
    count = len(offsets)+1
    assert count < root and root > max(ROWS)
    k = 840*prod(ROWS)*prod(primerange(2,count+1))
    step = k*lcm(*((b+h)*abs(h) for h in offsets))
    assert gcd(step,b)==1
    for h in offsets:
        assert step % ((b+h)*k*abs(h)) == 0
    for ell in primerange(2,count+1):
        assert b%ell and step%ell==0
        assert all((step//(b+h))%ell==0 for h in offsets)
    for f in labels:
        assert gcd(f,b)==1 and jacobi_symbol(-1,f)==-1
        assert all(jacobi_symbol(r,f)==1 for r in factorint((b+f)//4))
    print('family, root, labels, forms', family, root, len(labels), count)


if __name__ == '__main__':
    control()
    for family, root in ROOTS.items():
        local(family,root)
