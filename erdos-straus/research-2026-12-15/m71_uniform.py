"""Classify a single uniform formula with rational functions f,Q on each prime progression."""
from sympy import divisors
from sympy.ntheory.modular import crt
from math import gcd
from functools import lru_cache
@lru_cache(None)
def ds(n):return tuple(divisors(n))
def scan(a,L):
    B=L//4
    fixed=[(f,(4*h+1)//f) for h in ds(B*B) for f in ds(4*h+1) if f%4==3 and ((a+f)//4)**2%h==0]
    N=[]
    for f in ds(L):
        if f%4!=3:continue
        n=gcd((a+f)//4,B)
        z=(a+f)//(4*n)
        for h in ds(n*n):
            for i in (1,2):
                if (4*h*z**i+1)%f==0:N.append((f,n,h,i))
    M=[]
    for n in ds(B):
        for h in ds(n*n):
            for Q in ds(n+h):
                if Q%4==3 and (a*Q+1)%(4*n)==0 and gcd((a*Q+1)//4,B)==n:
                    M.append((Q,n,h))
    return fixed,N,M
if __name__=='__main__':
 for b in [7,61]:
    for w in [4,7,13,16,22,25]:
        a,L=map(int,crt([71,256,27,5],[b,57,w,1]))
        assert gcd(a,L)==1
        F,N,M=scan(a,L)
        print(b,w,a,L,len(F),len(N),len(M),N[:6],M[:6],flush=True)
