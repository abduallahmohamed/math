"""Produce checkable point certificates. No CM result is required by the verifier."""
from math import gcd,prod
from primecert43 import mul
from least43orders import candidates,js,F
from sympy import factorint,isprime,sqrt_mod
from functools import lru_cache
import json
D={}
def point(n,m,d,q):
 j=js[d]
 u=next(i for i in range(2,1000) if pow(i,n//2,n)!=1 and (n%3!=1 or pow(i,n//3,n)!=1))
 for i in range(6 if d==3 else 4 if d==4 else 2):
  t=pow(u,i,n)
  if d==3:a,b=0,t
  elif d==4:a,b=t,0
  else:
   g=j*pow(1728-j,-1,n)%n
   a,b=3*g*t*t%n,2*g*t**3%n
  for x in range(2,100):
   y=sqrt_mod(x**3+a*x+b,n)
   if not y:continue
   P=mul(n,a,(x,int(y)),m//q)
   if P and mul(n,a,P,q) is None:return [q,a,b,*P]
   break
 raise ValueError(n,m,d)
@lru_cache(None)
def build(n):
 if n<10000:return
 print('solve',n,flush=True)
 for lim in ([None] if n<10**26 else [1000,10000,100000,None]):
  for m,d in dict([(n-1,-1)]+([] if lim==None else list(candidates(n)))).items():
   try:parts=factorint(int(m),limit=lim)
   except ValueError:continue
   q=int(max(parts))
   if d==-1 and all(isprime(x) for x in parts):
    L=[int(x) for x,e in parts.items() for _ in range(e)]
    for x in set(L):build(x)
    D[n]=['L',sorted(L)]
    return
   if q*q>9*n and q<n and isprime(q):
    build(q)
    D[n]=['P',q] if d==-1 else ['E',*point(n,m,d,q)]
    return
if __name__=='__main__':
 for j,(x,y) in enumerate(F):
  build((x+2332179*y)//(127 if j==4 else 1))
  with open('least43primes.json','w') as out:json.dump(D,out,indent=1)
