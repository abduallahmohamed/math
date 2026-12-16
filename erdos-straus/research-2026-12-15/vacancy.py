"""Targeted checks for the residue bound, including the overlapping case."""
from fractions import Fraction
from itertools import combinations
from math import gcd
from monotone_seed import check
from closure_check import cert, divs


def counts(D, G, p, s):
    neg = {-v % G for v in D}
    V = {x for x in range(1, G) if gcd(x, G) == 1}
    assert D <= V and gcd(p, G) == 1
    h, m = len(V)//2, len(D)
    holes = V - (D | neg)
    def overlap(i):
        return {x for x in D if x*pow(p, i, G) % G in neg}
    same, step, far = map(overlap, (0, 1, s))
    assert len(holes) == 2*(h-m)+len(same)
    both = {x for x in same if x*pow(p,s,G) % G in same}
    both_step = {x for x in same if x*p % G in same}
    assert 2*len(far)-len(both) <= (s-1)*len(holes)+s*(2*len(step)-len(both_step))
    if not (same or step):
        for x in far:
            assert any(x*pow(p, j, G) % G in holes for j in range(1, s))
        assert len(far) <= (s-1)*(h-m)
    return h, m, len(same), len(step), len(far)


def row(p, q, a, b, s, sharp):
    cert(p)
    assert p % 24 == 1 and q % 4 == 3 and p > q
    n = (p+q)//4
    assert gcd(a, b) == 1 and n % (a*b) == 0 and (a+b*p**s) % q == 0
    k = n//(a*b)
    D = {v % q for v in divs(n)}
    E = {v % q for v in divs(k)}
    rho = Fraction(len(divs(k)), len(divs(n)))
    h, m, i0, i1, far = counts(D, q, p, s)
    assert m*rho <= len(E) <= far
    assert all((b*x) % q in D and (-p**s*b*x) % q in D for x in E)
    cap = h*(s-1)/(s-1+rho)
    print('p q n s a b', p,q,n,s,a,b, 'h m |E| rho cap',h,m,len(E),rho,cap,
          'I0 I1 Is',i0,i1,far)
    if sharp:
        assert all(E.isdisjoint({x*pow(p,j,q) % q for x in E}) for j in (s-1,s,s+1))
        assert i0 == i1 == 0 and cap == m and m*rho == len(E) == far
    else:
        assert m > cap and not i0 and i1
        assert (1+p*15) % q == 0 and n % 15 == 0
        print('verified solution',check(p, q, (4*n*15+1)//q))


def finite_control():
    # All subsets and multiplying units in these small groups, with and
    # without overlapping signs. A control for the inequality, not a sieve.
    cases = equal = without_correction = 0
    for q in (7, 9, 15):
        G = [x for x in range(1, q) if gcd(x, q) == 1]
        for j in range(len(G)+1):
            for T in combinations(G, j):
                for p in G:
                    for s in (2, 3, 4):
                        h, m, i0, i1, far = counts(set(T), q, p, s)
                        cases += 1
                        same = set(T) & {-x % q for x in T}
                        dup = sum(x*pow(p,s,q) % q in same for x in same)
                        right = (s-1)*(2*(h-m)+i0)+2*s*i1
                        equal += 0 < 2*far-dup == right
                        without_correction += 2*far > right
    assert equal and without_correction
    print('finite cases, positive equalities, failures without duplicate correction',
          cases, equal, without_correction)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    row(1153,47,1,10,2,False)
    row(5281,31,1,83,2,True)
    row(8641,63,1,17,2,True)
    row(11953,35,1,3,5,True)
    assert counts({1,2,4,13},15,4,2) == (4,4,2,0,2)
    for p, expected in [(1489, {14,2,7}), (3049, {14,8,9})]:
        cert(p)
        n=(p+19)//4
        assert all(pow(r,p//2,p) == p-1 for r in (13,n//13))
        assert {4*r*k % 19 for r in (13, n//13) for k in (1,n//r)} == expected
        print('paired targets',p,sorted(expected),(-1 % 19, -p*p % 19))
    for c in (5,29):
        values={d%c for d in divs((73+c)//2)}
        assert (-73)%c not in values
        print('paired C',c,sorted(values))
    finite_control()
