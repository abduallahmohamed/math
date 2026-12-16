"""F6 when the prime is 1 off two exceptional components. Search by the smaller coordinates."""
from f3_lift import residue,powers
from math import isqrt,gcd
from mixed import least,pairs_for
from collections import Counter
from sys import argv

def check(c,d,P,R,U,x,y,z,k):
 q=4*x*y*z-1;w=4*x*y*k-1
 if (q+P)%R or gcd(x*y,143)>1:return
 assert (w*P+1)%R==0 and q*w==4*U*x*x*y+1
 B,D=c*x,d*y
 m=4*B*D
 assert (q+1)%(4*x*y)==0 and (4*B*B*D+1)%q==0
 return B,D,q

def search(c,d,u=2,v=15):
 R=c*d;U=c*R
 P=residue(R,u,v);J=isqrt(c)+1
 out=set()
 for side,p in enumerate((P,pow(P,-1,R))):
  for q in range(least(-p,R,1),4*R*J,4*R):
   H=(q+1)//4
   for x,y in pairs_for(H):
    z=H//(x*y)
    k,r=divmod(U*x+z,q)
    if r:continue
    record=check(c,d,P,R,U,x,y,k if side else z,z if side else k)
    if record:out.add(record)
 for t in range((-U)%4,2*U//(4*R*J-1)+1,4):
  H=(U+t)//4
  for z,k in pairs_for(H):
   if (z+P*k)%R:continue
   x,rem=divmod(z+k,t)
   if rem:continue
   y=H//(z*k)
   record=check(c,d,P,R,U,x,y,z,k)
   if record:out.add(record)
 return out

def brute(c,d,u,v):
 R=c*d;U=c*R
 P=residue(R,u,v)
 out=set()
 # Take k<=z by exchanging. Then 4*y*k^2<=U+2*k and w*t=U+4*y*k^2.
 from sympy import divisors
 for k in range(1,(1+isqrt(1+4*U))//4+1):
  for y in range(1,(U+2*k)//(4*k*k)+1):
   for w in divisors(U+4*y*k*k):
    x,r=divmod(w+1,4*y*k)
    if r or gcd(x*y,143)>1:continue
    z,r=divmod(U*x+k,w)
    if r or z<k:continue
    q=4*x*y*z-1
    for h in (q,w):
     if (h+P)%R==0:out.add((c*x,d*y,h))
 return out

def controls():
 stats=Counter()
 for c,d in ((1,11),(1,13),(11,11),(13,11),(1,143)):
  for u,v in ((2,15),(7,6),(8,9),(10,12),(3,2),(4,8),(1,1)):
   A=search(c,d,u,v);B=brute(c,d,u,v)
   assert A==B,(c,d,u,v,A,B)
   stats[bool(A)]+=1
 print('controls with and without hits',stats[True],stats[False])
 assert all(stats.values()) and len(stats)==2

def sweep(K):
 stats=Counter();low=None
 for a in powers(11,K//4):
  for b in powers(13,K//(4*a)):
   R=a*b
   for e in powers(11,a):
    for f in powers(13,b):
     d=e*f;c=R//d
     if (sum(1 for _ in powers(11,e))+sum(1 for _ in powers(13,f)))%2==0:continue
     stats['components']+=1
     A=search(c,d)
     for B,D,q in A:
      assert (q+residue(4*B*D,2,15))%(4*B*D)==0
      stats['all']+=1
      if 4*B*D<=K:stats['bounded']+=1
      low=min(low or (4*B*D,B,D,q),(4*B*D,B,D,q))
 print('cutoff',K,stats,'smallest match',low)
if __name__=='__main__':
 if len(argv)==1:controls()
 else:sweep(int(argv[1]))
