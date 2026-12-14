"""Exact F3 exclusions indexed by the exceptional component R rather than a bound on m."""
from math import gcd, isqrt
from sympy import divisors
from f3_lift import component, powers, residue, lift
from sys import argv

def roots_table(r):
 return {i*i%r:i for i in range(1,(r+1)//2)}
small={r:roots_table(r) for r in (11,13)}
def roots(u,r,a):
 if a==1:return [0]
 x=small[r].get(u%r)
 if x is None:return []
 h=r
 while h<a:
  h=min(h*h,a)
  x=(x-(x*x-u)*pow(2*x,-1,h))%h
 return [x,a-x]
def squares(h,D,a,b):
 # h is the target for 4Dx^2
 R=a*b
 v=h*pow(4*D,-1,R)%R
 z=pow(a,-1,b)
 for i in roots(v,11,a):
  for j in roots(v,13,b):
   yield i+a*((j-i)*z%b)
def choices(h,a,b):
 R=a*b
 limit=(R-1)//2
 L=isqrt(limit)
 for x in range(1,L+1):
  if gcd(x,R)>1:continue
  D=h*pow(4*x*x,-1,R)%R
  if x*D<=limit:yield x,D
 for D in range(1,limit//(L+1)+1):
  if gcd(D,R)>1:continue
  for x in squares(h,D,a,b):
   if L<x and x*D<=limit:yield x,D
def run(a,b,u,v):
 R=a*b
 r=residue(R,u,v)
 assert R>1 and gcd(r*(r+1),R)==1
 out=set();count=0
 for side in (0,1):
  h=(-r if not side else -pow(r,-1,R))%R
  for x,D in choices(h,a,b):
   count+=1
   t=4*x*x*D
   assert t%R==h and 2*x*D<R
   for z in divisors(t+1):
    z=int(z)
    if z>=R:break
    if (R+z)%(4*x*D):continue
    s=(t+1)//z
    if gcd(s,143)>1:continue
    m=R*s
    y=(m+1)//(4*x*D)
    B,C=(x,y) if not side else (y,x)
    assert x<y and 4*B*C*D-1==m and (B+residue(m,u,v)*C)%m==0
    out.add(m)
 return sorted(out),count
def controls():
 K=12003
 for u,v in ((2,1),(2,2),(2,15),(6,9),(6,22),(3,4),(8,5),(7,6)):
  found=set()
  for a in powers(11,K):
   for b in powers(13,K//a):
    R=a*b
    if R>1:
     found.update(m for m in run(a,b,u,v)[0] if m<=K)
     if R<=200:
      r=residue(R,u,v)
      for h in (-r%R,-pow(r,-1,R)%R):
       assert sorted(choices(h,a,b))==[(x,d) for x in range(1,R) for d in range(1,(R-1)//(2*x)+1) if 4*x*x*d%R==h]
  assert sorted(found)==lift(K,u,v)[0]
  print('controls',u,v,sorted(found))
def sweep(max_degree):
 count=0;total=0
 for k in range(1,max_degree+1,2):
  n=0
  for i in range(k+1):
   a,b=11**i,13**(k-i)
   sol,c=run(a,b,2,15)
   n+=c;total+=1
   if sol:print('HIT',i,k-i,sol,flush=True)
  count+=n
  print('degree',k,'pairs',k+1,'surviving x,D,orientation',n,flush=True)
 print('total exponent pairs',total,'total candidates',count)
if __name__=='__main__':
 if len(argv)==1:controls()
 else:sweep(int(argv[1]))
