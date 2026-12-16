"""Two independent finite equations for the first and third powers of 37."""
from math import gcd,isqrt
from external_37 import tuples
from mixed_levels import candidates
from functools import lru_cache

@lru_cache(None)
def divisors(E):
    return {k for d in range(1,isqrt(E)+1) if E%d==0 for k in (d,E//d)}

def via_E(L):
    out=[]
    for a in range(1,L//2+1):
        if gcd(a,L)>1: continue
        for E in range(L//(4*a)+1,2*L*a//(4*a*a-1)+1):
            z=4*E*a-L
            for m in divisors(E):
                b,rem=divmod(L*a+m,z)
                if rem or b<a or gcd(a,b)!=1:continue
                c=E//m
                s,r=divmod(a+b,m)
                if r or gcd(s,L)!=1:continue
                for x,y in [(a,b),(b,a)]:
                    if (2*x+y)%L==0:
                        assert 4*c*x*y==L*s+1
                        out.append((L*s,x,y,c,m,s))
    return sorted(out)

if __name__=='__main__':
    for L in [13,37,37**3]:
        hits=via_E(L)
        assert hits==sorted((L*s,x,y,c,m,s) for x,y,c,m,n,s in candidates(L))
        if L<=37:assert hits==tuples(L)
        print('L, all tuples (d,x,y,c,m,s)',L,hits)
