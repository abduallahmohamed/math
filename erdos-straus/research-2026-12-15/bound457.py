"""Bounded check via minimal complementary shifts, independent of the previous component sweep."""
from math import gcd,isqrt
from sympy import divisors
from functools import lru_cache
from collections import Counter
from sys import argv
from mixed import least
from f3_lift import residue,powers
from f6_profile import search
from split457 import run
@lru_cache(None)
def divs(n):return tuple(int(x) for x in divisors(n))
def components(X):
 for i,a in enumerate(powers(11,X//4)):
  for j,b in enumerate(powers(13,X//(4*a))):
   yield i,j,a,b

def small6(c,d,X,u,v):
 R=c*d
 # xy <= X/(4R). Product P modulo 4Rxy from CRT.
 for h in range(1,X//(4*R)+1):
  if gcd(h,143)>1:continue
  m=4*R*h
  P=residue(m,u,v)
  q=m-P;w=m-pow(P,-1,m)
  for x in divs(h):
   n=m*c*x+1
   if n%q==0:yield c*x,d*(h//x),q
   if n%w==0 and n//w>m:yield c*x,d*(h//x),n//w
def all6(X,u=2,v=15,threshold=300000):
 stats=Counter();out=[]
 for i,j,a,b in components(X):
  for i0 in range(i+1):
   for j0 in range(j+1):
    if (i0+j0)%2!=1:continue
    d=11**i0*13**j0
    R=a*b;c=R//d
    if X//(4*R) <= threshold:
     stats['direct']+=1
     out.extend(small6(c,d,X,u,v))
    else:
     stats['split']+=1
     for B,D,q in search(c,d,u,v):
      if 4*B*D<=X:out.append((B,D,q))
 return sorted(out),stats

def bounded(R,w,X,u,v):
 # enumerate z = w*s first, then all admissible h, then a,b.
 P=residue(R*w,u,v)
 z0=least(w*((-P*pow(w,-1,R))%R),R*w,1)
 for z in range(z0,X//(4*R)+1,4*R*w):
  if gcd(z//w,143)>1:continue
  L=X//(4*R*z)
  Z=residue(z,u,v)
  for h in divs((z+1)//4):
   if h>L:break
   if gcd(h,143)>1:continue
   n=R*h
   for a in divs(n):
    b=n//a
    if (Z+4*a*n)%z==0:yield (4,a,b,z)
    if (Z*a+b)%z==0 and gcd(a,b)==1:yield (5,a,b,z)
    if (Z*Z+4*a*n)%z==0:yield (7,a,b,z)

def mixed(X,u=2,v=15):
 out=set();stats=Counter()
 for i,j,a,b in components(X):
  if not i or not j:continue
  for R,w in ((a,b),(b,a)):
   P=residue(R,u,v)
   z0=least(w*((-P*pow(w,-1,R))%R),R*w,1)
   num=(X//(4*R)-z0)//(4*R*w)+1
   if num<=0:
    stats['size exclusion']+=1
   elif num<=w*(1+isqrt(R)):
    stats['direct']+=1;stats['z']+=num
    out.update(bounded(R,w,X,u,v))
   else:
    stats['split']+=1
    A=run(R,w,u,v)
    out.update((f,x,y,z) for f,x,y,z in A if 4*x*y*z<=X and (f!=5 or gcd(x,y)==1))
 return sorted(out),stats
def controls():
 for u,v in [(7,6),(8,9),(10,12),(3,2),(4,8),(2,3)]:
  X=500000
  a,_=all6(X,u,v,threshold=1000000)
  b,_=all6(X,u,v,threshold=0)
  assert a==b
  H,S=mixed(X,u,v)
  C=set()
  for i,j,a0,b0 in components(X):
   if i*j:
    for R,w in ((a0,b0),(b0,a0)):C.update(bounded(R,w,X,u,v))
  assert sorted(C)==H
  print('control',u,v,'F6',len(a),'mixed',len(C))
if __name__=='__main__':
 if len(argv)==1:controls()
 else:
  X=int(argv[1]);f=argv[2]
  h,stats=(all6 if f=='6' else mixed)(X)
  print('X',X,'family',f,stats,'hits',len(h),h[:3])
