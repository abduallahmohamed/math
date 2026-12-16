"""Historical prototype. Checks only the least y residue. Use local11.py in the dated snapshot for complete checks."""
from math import gcd
import sys
from sympy import divisors
from functools import lru_cache
@lru_cache(None)
def div(n):return list(map(int,divisors(n)))
def strip(n,r):
 a=1
 while n%r==0:n//=r;a*=r
 return n,a
def model(q,u,v):
 p,m=1,1
 for r,a in ((11,u),(13,v)):
  s,t=strip(q,r)
  if t>1:p+=(a-p)*pow(s,-1,t)%t*s
 p%=q
 for j in (0,1):
  H=(q+1)//4
  for r,a in ((11,u),(13,v)):
   H=strip(H,r)[0]*strip(q*a+1 if j else q+a,r)[1]
  C=(1 if j else p)*pow(4*H,-1,q)%q
  if p==C==1:continue
  if p==1 and H<q-1 and C==1:continue
  for t in (1,C,pow(C,-1,q)):
   for d in (1,) if j else (1,p):
    if (t+d)%q==0:return j,H,t,d,1,1
    for x in div(H):
     y=(-t*x*pow(d,-1,q))%q
     if H%(x*y)==0:return j,H,t,d,x,y
if __name__=='__main__':
 u,v=map(int,sys.argv[1:])
 n=0
 for q in range(3,1000000,4):
  z=model(q,u,v)
  if z:
   print(q,u,v,z,flush=True); n+=1
   if n>=5:break
 print('end',u,v,q)
