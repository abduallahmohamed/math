"""Independent bounded mixed search. Enumerate h first, then s in its prescribed class."""
from math import gcd,isqrt
from collections import Counter
from sys import argv
from sympy import divisors
from functools import lru_cache

@lru_cache(2048)
def divs(n):return tuple(map(int,divisors(n)))
def replay(X,u=2,v=15):
 counts=Counter(); found=set()
 for r,l,P,Q in ((11,13,u,v),(13,11,v,u)):
  R=r
  while 4*R*l<=X:
   w=l
   while 4*R*w<=X:
    counts['systems']+=1
    for h in range(1,isqrt(X//(12*R))+1):
     if gcd(h,143)>1:continue
     N=R*h;M=4*N
     S=X//(M*w)
     if not S:break
     # s=-1/w modulo 4h and s=-P/w modulo R
     p=1+4*h*((P-1)*pow(4*h,-1,R)%R)
     s0=(-p*pow(w,-1,M))%M
     if s0>S:continue
     counts['h']+=1
     for a in divs(N):
      b=N//a
      req=[]
      if (Q+M*a)%w==0:req.append((4,1+M*a))
      if (Q*a+b)%w==0:req.append((5,a+b))
      if (Q*Q+M*a)%w==0:req.append((7,1+M*a))
      for f,n in req:
       lim=min(S,n)
       if s0>lim:continue
       counts['intervals']+=1
       if lim//M<1000:
        vals=(s for s in range(s0,lim+1,M) if n%s==0)
       else:
        vals=(s for s in divs(n) if s<=lim and s%M==s0)
       for s in vals:
        if gcd(s,143)==1:found.add((f,a,b,w*s))
    w*=l
   R*=r
 return counts,found
if __name__=='__main__':
 for u,v,K in ((3,2,500000),(4,8,500000),(2,15,int(argv[1]))):
  stats,H=replay(K,u,v)
  print('profile',u,v,'X',K,stats,'hits',len(H),sorted(H)[:3],flush=True)
