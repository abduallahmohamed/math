"""Set O=None. Every nontrivial denominator is inverted modulo n,
so the addition chain is valid over every prime field dividing n."""
from math import gcd,prod,isqrt
from functools import lru_cache
import json
def mul(n,a,X,k):
 def plus(P,Q):
    if P is None:return Q
    if Q is None:return P
    x,y=P;u,v=Q
    if x==u:
        if (v+y)%n==0:return None
        assert v==y
        t=(3*x*x+a)*pow(2*y,-1,n)%n
    else:
        t=(v-y)*pow(u-x,-1,n)%n
    w=(t*t-x-u)%n
    return (w,(t*(x-w)-y)%n)
 S=None
 for b in bin(k)[2:]:
    S=plus(S,S)
    if b=='1':S=plus(S,X)
 return S
@lru_cache(None)
def prove(n):
 assert type(n)==int and n>1
 if n<10000:
    assert all(n%r for r in range(2,isqrt(n)+1))
    return
 with open('least43primes.json') as stream:mode,*data=json.load(stream)[str(n)]
 if mode=='E':
    q,a,b,x,y=data
    assert 1<q<n and q*q>9*n
    prove(q)
    assert gcd(6*(4*a**3+27*b*b),n)==1 and (y*y-x**3-a*x-b)%n==0
    assert mul(n,a,(x,y),q) is None
    # A prime divisor r <= sqrt(n) would give a point of order q
    # on a curve of at most 2r+1 points, impossible.
 else:
    if mode=='L':
        qs,=data
        assert prod(qs)==n-1
    else:
        assert mode=='P'
        q,=data
        assert (n-1)%q==0 and q*q>n
        qs=[q]
    for r in set(qs):
        assert 1<r<n
        prove(r)
        assert any(pow(t,n-1,n)==1 and gcd(pow(t,(n-1)//r,n)-1,n)==1 for t in range(2,200))
