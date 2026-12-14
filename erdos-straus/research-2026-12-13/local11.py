"""Finite obstruction to small cutoffs when the least nonsquare is 11."""
from functools import lru_cache
from math import gcd
from recurrence import test, shifts, modulus, lcm
from sys import argv

@lru_cache(None)
def divisors_sorted(n):
 if n==1:return (1,)
 d=2
 while d*d<=n and n%d:d+=1
 if d*d>n:return (1,n)
 m=n
 while m%d==0:m//=d
 out=[]
 for t in divisors_sorted(m):
  a=t
  while a<=n and n%a==0:
   out.append(a)
   if a//t==n//m:break
   a*=d
 return tuple(out)
def remove(n,r):
 while n%r==0:n//=r
 return n
def local(q,u,v):
 # Impose p = u at 11, v at 13 and 1 elsewhere to the finite precision needed.
 p=1
 for r,a in ((11,u),(13,v)):
  s=remove(q,r)
  t=q//s
  if t>1:p+=(a-p)*pow(s,-1,t)%t*s
 p%=q
 base=remove(remove((q+1)//4,11),13)
 for j in (0,1):
  H=base
  for r,a in ((11,u),(13,v)):
   z=q*a+1 if j else q+a
   H*=z//remove(z,r)
  C=(1 if j else p)*pow(4*H,-1,q)%q
  if p==C==1 and H<q-1:continue
  for d in (1,) if j else (1,p):
   for t in (1,C,pow(C,-1,q)):
    k=(-t*pow(d,-1,q))%q
    for x in divisors_sorted(H):
     y=k*x%q
     if H%(x*y)==0:return j,H,t,d,x,y
     if H//x>=y+q:
      for b in divisors_sorted(H//x):
       if b%q==y:return j,H,t,d,x,b
def first(u,v,K):
 return next(((q,z) for q in shifts(K) if (z:=local(q,u,v))),None)
def controls():
 from sympy import divisors
 for n in range(1,5001):assert sorted(divisors_sorted(n))==divisors(n)
 K=255
 L=lcm(24,*(4*q*modulus(q,K) for q in shifts(K)))
 for u,v in ((2,1),(2,2),(2,15),(6,9),(6,22),(2,28)):
  p=1
  for r,a in ((11,u),(13,v)):
   m=remove(L,r);p+=(a-p)*pow(m,-1,L//m)%(L//m)*m
  assert gcd(p,L)==1
  for q in shifts(K):
   if test(p,q,K)[1]:assert local(q,u,v)
  print('profile',u,v,'first through 12003',first(u,v,12003))
 assert first(2,1,143)[0]==143
 assert first(2,2,11999)[0]==11999
 assert first(6,22,1287)[0]==1287
if __name__=='__main__':
 if len(argv)==1:controls()
 else:
  u,v,K=map(int,argv[1:])
  print('profile',u,v,'through',K,'first',first(u,v,K))
