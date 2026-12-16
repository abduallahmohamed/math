"""Check the small cofactor equivalence against unrestricted divisor enumeration."""
from collections import Counter
from math import isqrt
from sympy import primerange, divisors, factorint
from omission import enumerate_hit

def families(p,q,h,N):
    # x/y alone or with r or 1/r, where W=h*r, r prime.
    out=set()
    for x in divisors(h):
        for y in divisors(h//x):
            if (x+y)%q==0:out.add('plain')
            if N and (x+p*y)%q==0:out.add('plain6')
    for d in divisors(h*h):
        if (4*d+1)%q==0:out.add('one')
        if N and (4*d+p)%q==0:out.add('p')
        if N and (4*d+p*p)%q==0:out.add('p2')
    return out

def controls():
    counts=Counter();ex={}
    for p in primerange(73,1900):
        if p%24!=1:continue
        for q in range(3,min(300,p),4):
            for N in (True,False):
                w=(p+q)//4 if N else (p*q+1)//4
                h=w//max(factorint(w))
                tests=families(p,q,h,N)
                assert bool(tests)==enumerate_hit(p,q,6 if N else 2)
                small=q>4*h*h+1
                if small:
                    assert tests <= {'plain6','p','p2'}
                    if not N:assert not tests
                    if N and h==1:assert bool(tests)==any(v%q==0 for v in (p+1,p+4,p*p+4))
                counts[N,small,bool(tests)]+=1
                for k in tests:ex.setdefault(k,(p,q,h,N))
    assert len(ex)==5 and counts[False,True,False] and counts[True,True,True]
    print('N, small cofactor, hit',sorted(counts.items()))
    print('examples for the five conditions',sorted(ex.items()))

if __name__=='__main__':controls()
