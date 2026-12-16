"""Six families. Sieve exact congruences and check representatives via integer arithmetic."""
from math import gcd,prod
from collections import Counter
from functools import lru_cache
from itertools import combinations
from shared13 import cert,ff
from least43gap import check,info,step
P=(2,3,5,7,11,13,17,19)
L=4*prod(P)
C=(1,121,169,289,361,529)
def divs(P):
    D=[1]
    for x in P:D += [d*x for d in D]
    return sorted(D)
labels=[q for q in divs(P) if q%4==3]
@lru_cache(None)
def targets(q,g):
    # Solutions for W=gz, H=d*z^e. Return masks for q residues of p.
    D=[1]
    for x in P:
        if g%x==0:D += [d*y for d in D for y in (x,x*x)]
    u=pow(4*g,-1,q)
    zero=any((4*d+1)%q==0 for d in D)
    one={-g*pow(d,-1,q)%q:d for d in D}
    two={-4*g*g*pow(d,-1,q)%q:d for d in D}
    return zero,one,two
def mask(p):
    m=0
    for q in labels:
        if m==7:break
        r=p%q
        n=gcd((p+q)//4,L//4)
        if n>1:
            z,x,y=targets(q,n)
            if z:m|=1
            if r in x:m|=2
            if r*r%q in y:m|=4
        h=gcd((p*q+1)//4,L//4)
        if h>1:
            z,x,y=targets(q,h)
            if z or 1 in y:m|=1
            if 1 in x:m|=2
    return m
if __name__=='__main__':
    assert C==tuple(sorted({x*x%840 for x in range(840) if gcd(x,840)==1}))
    print(L,len(labels))
    for a in C:
        counts=Counter()
        for p in range(a,L,840):
            if gcd(p,L)>1:continue
            m=mask(p)
            square=all(pow(p,x//2,x)==1 for x in P[4:])
            assert not (square and m)
            counts[m]+=1
        print(a,[counts[i] for i in range(8)],sum(counts.values()),flush=True)
