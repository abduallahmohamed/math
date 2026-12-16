"""Detect an F6 encoding with both roots 1 at either of two shift types."""
from math import gcd
from collections import Counter
from fractions import Fraction
from sympy import factorint, primerange, isprime
from offset import split, divisors
from dual import triple, pairs
from square_pair import reconstruct

def trim(p,q,f):
    s = (p-1)//4
    W = (p+q)//4 if f==6 else (p*q+1)//4
    g = gcd(s,(q+1)//4)
    assert g==gcd(s,W)
    V = g*split(W,g)
    assert W%V==0 and split(V,s)*g==V
    return W,V

def explicit(p,q,f,d):
    # d is B^2 D with D squarefree, so BD is the least m with d | m^2.
    B,D = 1,1
    for r,n in factorint(d).items():
        B *= int(r)**(n//2)
        D *= int(r)**(n%2)
    assert B*B*D==d
    u = q if f==6 else (4*d+1)//q
    w = (4*d+1)//u
    exact = triple(p,6,(B,D,u))
    if f==2:
        A = (p*q+1)//(4*B*D)
        assert A+B==q*((p+u)//(4*B*D))
        assert triple(p,2,(A,B,q))==exact
    c = split(B,p-1)
    v = split(D,p-1)
    x,y = B//c,D//v
    h = x*y
    assert (p-1)%(4*h)==0
    z,k = (u+1)//(4*h),(w+1)//(4*h)
    t = (z+k)//x
    assert (B,D,u) in reconstruct(p,1,1,c,v,t,y*z*z)

def check_small():
    totals = Counter()
    for p in primerange(61,3000):
        if p%24!=1: continue
        for q in range(3,56,4):
            for f in (2,6):
                W,V = trim(p,q,f)
                expected = set()
                for A,B,C,D in pairs(p,q,f):
                    d=A*A*D
                    assert W*W%d==0 and (4*d+1)%q==0
                    if (p-1)%(4*(A*D//split(A*D,p-1)))==0: expected.add(d)
                found = {d for d in divisors(V*V) if (4*d+1)%q==0}
                assert expected==found
                for d in found: explicit(p,q,f,d)
                totals[f,'tests']+=1
                totals[f,'matches']+=len(found)
                totals[f,'misses']+=int(not found)
    print('small independently enumerated',sorted(totals.items()))

def target(W,q):
    reps={1:1}
    for r,n in factorint(W).items():
        r=int(r)
        prior=list(reps.items())
        for a,b in prior:
            for j in range(1,2*n+1):
                d=b*r**j
                if (4*d+1)%q==0: return d
                reps.setdefault(d%q,d)
    return None

def saved():
    with open('big.check') as fp:P=[int(l.split()[0]) for l in fp]
    counts=Counter()
    for p in P:
        best = {}
        for q in range(3,144,4):
            for f in (6,2):
                W,V=trim(p,q,f)
                if f==6: Nloss=W//V
                else:
                    common=gcd(Nloss,W//V)
                    assert common in (1,2)
                    counts['common',common]+=1
                d=target(V,q)
                if d:
                    if ('unit',f) not in best: explicit(p,q,f,d)
                    best.setdefault(('unit',f),q)
                if d or (W!=V and target(W,q)):
                    best.setdefault(('any',f),q)
                    if not d:counts['lost',f]+=1

        for k in ('unit','any'):
            for lim in (31,55,143):
                for which in [(2,),(6,),(2,6)]:
                    counts[k,lim,which]+=int(any(best.get((k,f),999)<=lim for f in which))
        if min(best.get(('unit',f),999) for f in (2,6))>min(best.get(('any',f),999) for f in (2,6)):
            print('delayed',p,*[min(best.get((k,f),999) for f in (2,6)) for k in ('any','unit')])
            counts['later']+=1
    print('selected primes',len(P),'unit pair first success delayed or lost by 143',counts['later'])
    for lim in (31,55,143):
        for k in ('any','unit'):
            print('shift limit',lim,k,'F2, F6, union',*[counts[k,lim,w] for w in [(2,),(6,),(2,6)]])
    print('common loss factor on evaluated pairs',counts['common',1],counts['common',2])
def density_check():
    C=Fraction(3,4)
    for r in primerange(3,1001):
        C*=1-Fraction(2,r*(r-1))
    lower=C*Fraction(998,1000)
    assert lower>Fraction(2,5)
    print('rigorous lower product bound rounded down',int(lower*10**9)/10**9)
    # Force the maximal loss densities at the first four primes.
    s0=2*3*5*7
    s=next(s0*a for a in range(1,10000) if gcd(a,s0)==1 and isprime(4*s0*a+1) and 4*s0*a+1>100000)
    p=4*s+1
    for Q in (1000,10000,100000):
        counts=Counter()
        for q in primerange(Q//2+1,Q+1):
            if q%4!=3:continue
            u=(q+1)//4
            badN=badM=False
            for r,v in factorint(s).items():
                badN |= (u+s)%(r**(v+1))==0
                badM |= (u-s)%(r**(v+1))==0
            W,V=trim(p,q,6)
            Y,Z=trim(p,q,2)
            assert badN==(W!=V) and badM==(Y!=Z)
            assert gcd(W//V,Y//Z)==(2 if (u+s)%(2*(s & -s))==0 else 1)
            counts[badN,badM]+=1
        print('p Q prime shifts, unchanged, N only lost, M only lost, both lost',p,Q,sum(counts.values()),*[counts[i,j] for i,j in [(0,0),(1,0),(0,1),(1,1)]])
        assert all(counts[i,j] for i in (0,1) for j in (0,1))
if __name__=='__main__':
    density_check()
    check_small()
    saved()
