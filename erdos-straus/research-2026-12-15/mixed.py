"""Finite exact search for F1/F2 on the prescribed mixed exceptional components."""
from math import gcd
from functools import lru_cache
from sympy import factorint
from f3_lift import residue
from sys import argv

def least(h,m,c):
 # z = h modulo m and z = -c modulo 4, for odd m and c.
 return h%m + m*((-c-h%m)*m%4)
def corners(u,v,r):
 return (least(-r,u*v,1),least(-v*pow(r,-1,u),u,v),least(-u*pow(r,-1,v),v,u))
@lru_cache(maxsize=4096)
def pairs_for(H):
 # all ordered (a,b) with ab dividing H
 out=[(1,1)]
 for p,e in factorint(H).items():
  p=int(p)
  block=[(p**i,p**j) for i in range(e+1) for j in range(e+1-i)]
  out=[(a*i,b*j) for a,b in out for i,j in block]
 return out
def records(u,v,r):
 R=u*v
 assert gcd(u,v)==1 and gcd(R,r)==1 and R%2
 Q,W,T=corners(u,v,r)
 for j,(c,m,A,B) in enumerate(((1,Q,u,v),(v,W,u,1),(u,T,v,1))):
  H=(m+c)//4
  h=H
  while (g:=gcd(h,R))>1:h//=g
  for a,b in pairs_for(h):
   d,remainder=divmod(A*a+B*b,m)
   if remainder:continue
   D=H//(a*b)
   x,y,k=[(a,b,d),(a,d,b),(d,a,b)][j]
   q,w,t=4*D*x*y-1,4*D*x*k-v,4*D*y*k-u
   assert min(q,w,t)>0 and q*k==u*x+v*y and w*y==u*x+k and t*x==v*y+k
   if (q+r)%R or gcd(x*y,R)>1 or gcd(x,y)>1:continue
   assert gcd(k,R)==1 and q*w==4*D*u*x*x+v and q*t==4*D*v*y*y+u
   assert w*t==4*D*k*k+R and (q-Q)%(4*R)==(w-W)%(4*u)==(t-T)%(4*v)==0
   assert (q==Q or w==W or t==T)
   yield (x,y,D,k,q,w,t)
def sweep(lo,hi):
 from collections import Counter
 for n in range(lo,hi+1,2):
  C=Counter()
  for i in range(1,n):
   a,b=11**i,13**(n-i);R=a*b
   p=residue(R,2,15)
   for side,(u,v) in enumerate(((a,b),(R,1))):
    for f,r in enumerate((p,pow(p,-1,R)),1):
     sols=sorted(set(records(u,v,r)))
     C[side,f]+=len(sols)
     if sols:print('hit',n,i,side,f,sols[:2],flush=True)
  print('degree',n,'cases',4*(n-1),'distinct hits',sum(C.values()),flush=True)
if __name__=='__main__':sweep(*map(int,argv[1:]))
