"""Exact F6 reconstruction and minimum recipe modulus from a fixed divisor target."""
from math import gcd
from sympy import divisors
from f3_lift import residue
from f6_profile import brute
from dual import triple
from collections import Counter

def invert(c,d,t,e,u,v):
 R=c*d;U=R*c;P=residue(R,u,v)
 assert gcd(P*(P-1),R)==1 and gcd(t,R)==1 and (U+t)%4==0
 H=(U+t)//4
 assert H*H%e==0 and (H+e)%t==(P*H+e)%R==0
 g=gcd(H,e);z=e//g;k=H//g
 assert gcd(z,k)==1 and H%(z*k)==0 and (z+k)%t==0
 x=(z+k)//t;y=H//(z*k)
 q=4*x*y*z-1
 assert q*k==U*x+z and (q+P)%R==0
 if gcd(x*y,143)!=1:return []
 sols=[]
 for l in divisors(y):
  if y%(l*l):continue
  B=c*l*x;D=d*y//(l*l);m=4*B*D
  p=residue(m,u,v)+3*m
  assert (p+q)%m==0 and (4*B*B*D+1)%q==0
  triple(p,6,(B,D,q))
  sols.append((B,D,q))
 return sols

def scan(c,d,u,v,stats):
 R=c*d;U=c*R;P=residue(R,u,v)
 # Independent upper bound using q,w >= 3.
 out=set()
 for t in range((-U)%4,U+1,4):
  if gcd(t,R)!=1:continue
  H=(U+t)//4
  for e in divisors(H*H):
   if (e+H)%t or (e+P*H)%R:continue
   V=invert(c,d,t,e,u,v)
   stats['targets']+=1
   if not V:stats['wrong component']+=1
   if len(V)>1:
    assert 4*V[-1][0]*V[-1][1]<4*V[0][0]*V[0][1]
    stats['multiple']+=1
   out.update(V)
 return out
if __name__=='__main__':
 stats=Counter()
 for c,d in ((1,11),(1,13),(1,143),(11,11),(13,13),(11,13),(13,11)):
  for u,v in ((2,15),(7,6),(8,9),(10,12),(3,2),(4,8),(6,3),(7,5),(6,10)):
   A=scan(c,d,u,v,stats);B=brute(c,d,u,v)
   assert A==B,(c,d,u,v,A,B)
   stats['cases']+=1;stats['hits']+=len(A)
 print(stats)
 for R,c,t,e in ((11,1,1,1),(11,1,5,16),(13,1,3,2),(143,11,27,5),(1859,143,3,80)):
  V=invert(c,R//c,t,e,7,6)
  print(R,c,t,e,'min modulus',min(4*a*b for a,b,q in V),'records',V)
