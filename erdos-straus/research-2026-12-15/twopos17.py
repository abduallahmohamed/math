"""Seek guaranteed small positions without prescribing the first successful row."""
from math import gcd,isqrt
from sympy import divisors
from functools import lru_cache

@lru_cache(None)
def ds(n):return tuple(divisors(n))

def forced(p,L):
    # Fixed first label dividing the period
    for f in ds(L//(L&-L)):
        if f%4!=3:continue
        n=gcd((p+f)//4,L//4)
        if gcd(n,f)!=1:continue
        z=p*pow(4*n,-1,f)%f
        for h in ds(n*n):
            if (4*h*z+1)%f==0 and (p+f)//(4*n)*8>f:
                yield ('F',f,n,h)
            if 8*gcd(h,n*n//h)<=f:continue
            if (4*h*z*z+1)%f==0:yield ('Y',f,n,h)
            if (4*h+1)%f==0:yield ('H',f,n,h)
    for n in ds(L//4):
        q=-pow(p,-1,4*n)%(4*n)
        if q<=n+1:
            for x in ds(n):
                if x*x>n or x*x>=2*q:break
                if (x+n//x)%q==0:yield ('Q',q,n,x)
        d=-p%(4*n)
        for g in ds(n):
            H=n*n//g
            if (4*H+1)%q==0 and (4*H+1)//q<8*g:
                yield ('H',(4*H+1)//q,n,H)
            if (4*H+1)%d==0 and d<8*g:
                yield ('H',d,n,H)
def lifts(a,L,q):
    for i in range(q):
        p=a+i*L
        if gcd(p,q)!=1:continue
        yield p,next(forced(p,L*q),None)
if __name__=='__main__':
    a,L=689761,813960
    for q in [2,3,5,7,11,13,17,19,23,31,37,41,43,47,53]:
        rows=list(lifts(a,L,q))
        print(q,'covered',sum(r is not None for p,r in rows),'of',len(rows),'omitted',sorted(p%q for p,r in rows if r is None), flush=True)
