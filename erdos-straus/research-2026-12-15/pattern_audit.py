"""Independent checks for the two obstruction patterns, using actual divisors."""
from math import prod
from collections import Counter
from sympy import primerange, factorint, isprime
from linear51 import inputs,D
from promotion import lucas, blocks, direct
from dual import pairs,triple
from omission import exact_small
from recurrence import values

def allowed(r):
    F=factorint(r)
    if 7 in F or 151 in F:return None
    residues=sorted(int(a)%51 for a,b in F.items() for _ in range(b) if a%51!=1)
    if residues==[49]:return 0
    if residues==[7,7]:return 1

def smoke():
    # Directly factor all r in the smoke slice and test the preliminary rules
    # on a deterministic subset plus all actual survivors.
    with open('pattern51.smoke') as fp: actual=dict(tuple(map(int,l.split())) for l in fp)
    with open('pattern51.survivors') as fp:
        assert actual=={i:h for i,h in (map(int,l.split()) for l in fp) if i<100000}
    total=Counter();tried=0
    for i in range(100000):
        p,r=inputs(i-3)
        v=allowed(r)
        if v is None:
            assert i not in actual
            continue
        total[v]+=1
        if i in actual or i%101==7:
            tried+=1
            keep=min(factorint(p))>180000
            for q in (3,7):
                if keep:keep=all(s>180000 or pow(int(s),(q-1)//2,q)==1
                     for W in values(p,q) for s in factorint(W) if s>=5)
            assert keep==(i in actual)
            if keep:assert actual[i]==v
    print('smoke totals, distinct factorization checks, remaining',dict(total),tried,len(actual))
    assert total==Counter({0:20767,1:762})

def exact():
    with open('pattern51.survivors') as fp:
        expected={i:h for i,h in (map(int,l.split()) for l in fp) if isprime(inputs(i-3)[0])}
    with open('pattern_exact.out') as fp:R=[tuple(map(int,l.split())) for l in fp]
    assert len(R)==len(expected) and {i:h for i,h,q,f in R}==expected
    print('post-screen primes',len(R))
    with open('pattern_exact.stats') as fp:table={(h,q):n for h,q,n in (map(int,l.split()) for l in fp)}
    assert len(table)==26
    for h in (0,1):
        assert all(table[h,q]==sum(v==h and s==q for _,v,s,_ in R) for q in range(11,52,4))
        print('pattern',h,'total',sum(table[h,q] for q in range(3,52,4)),'q=3,7,...,51',*[table[h,q] for q in range(3,52,4)])
    labels=Counter()
    for j,(i,h,q,f) in enumerate(R):
        if q<19 and j%139!=0:continue
        p,r=inputs(i-3)
        assert allowed(r)==h
        actual=None
        for s in range(3,q+1,4):
            # Same tie order as the signed search, N first then M.
            for g in (1,6,2):
                hit=next(pairs(p,s,g),None)
                if hit:
                    a,b,c,d=hit
                    den=triple(p,g,(a,d,s) if g==6 else (a,b,s))
                    if actual is None:actual=(s,g,hit,den)
            if actual:break
        assert actual[:2]==(q,f)
        if q>11: assert all(exact_small(p,11,g)!='forced' for g in (2,6))
        if q>23: assert all(exact_small(p,23,g)!='forced' for g in (2,6))
        labels[q]+=1
        if q>=(23 if h else 31):
            lucas(p)
            for a in factorint(r):lucas(int(a))
            V,_,H,C=blocks(p,51,2,55,False)
            assert V==D*r and H==1 and direct(p,51,2,V,H,C,2)==2
            print('extreme',p,r,factorint(r),actual)
    print('independent checks by q',sorted(labels.items()))
if __name__=='__main__':smoke();exact()
