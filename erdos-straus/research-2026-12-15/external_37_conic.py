"""Exact periodic check of the prime-power discriminant with fixed conic data."""
from math import gcd
from functools import lru_cache
from sympy import primerange
from collections import Counter

PER=5040
def masks(base,period=PER):
    # L=base^j. Odd j in [1,period). The square of L is periodic here.
    for q in primerange(3,2*period+2):
        if pow(base,2*period,q)!=1:continue
        sq={x*x%q for x in range(q)}
        weights=Counter()
        v=base**2%q
        for i in range(period//2):
            weights[v] |= 1<<i
            v=v*pow(base,4,q)%q
        assert v==base**2%q
        @lru_cache(None)
        def choose(D,B,q=q,weights=weights,sq=sq):
            return sum(w for v,w in weights.items() if (D*v-B)%q in sq)
        yield q,choose

def passes(J,c,m,checks,period=PER):
    D=(4*J-3)**2-8
    B=32*c*m*m
    S=(1<<(period//2))-1
    for q,mask in checks:
        S &= mask(D%q,B%q)
        if not S:return q,0
    return 0,S

def scan(limit):
    checks=list(masks(37))
    counts=Counter()
    unresolved=[]
    for c in range(2,limit+1):
        if pow(c,18,37)!=36:continue
        for m in range(1,limit//c+1):
            for n in range(1,limit//(c*m)+1):
                if gcd(n,m)>1 or m%37==0:continue
                J=c*m*n
                q,S=passes(J,c,m,checks)
                counts[q]+=1
                if S:unresolved.append((J,c,m,n,S.bit_count()))
    print('J<=',limit,'eligible',sum(counts.values()),'unresolved',counts[0],'largest prime eliminating a whole triple',max(counts))
    return unresolved

if __name__=='__main__':
    assert passes(2,2,1,list(masks(13)))[1]&1
    print(scan(4096)[:10])
