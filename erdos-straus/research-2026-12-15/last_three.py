"""Independent check for F4, F5, F7 using the ordinary part h of t=ab."""
from math import gcd,isqrt
from collections import Counter
from sympy import divisors
from sys import argv
from f3_lift import powers,residue

def verify(X,u=2,v=15):
 stats=Counter()
 hits=[]
 for a in powers(11,X//4):
  for b in powers(13,X//(4*a)):
   R=a*b
   P=residue(R,u,v)
   for h in range(1,isqrt(X//(12*R))+1):
    if gcd(h,143)>1:continue
    t=h*R
    bound=(X//(4*t)+1)//(4*h)
    # z=4hk-1, z=-P mod R
    k0=(1-P)*pow(4*h,-1,R)%R or R
    if k0>bound:continue
    stats['t']+=1
    factors=[int(x) for x in divisors(t)]
    # When R=1 and z is also coprime to 143, p is 1 on the full modulus.
    # No solution is possible in this case, by the square obstruction.
    if R==1:
     ks=(k for r in (11,13) for k in range(pow(4*h,-1,r),bound+1,r)
         if r==11 or (4*h*k-1)%11)
    else:ks=range(k0,bound+1,R)
    for k in ks:
     z=4*h*k-1
     assert z%4==3 and gcd(z,4*t)==1 and (z+P)%R==0
     stats['shifts']+=1
     p=residue(z,u,v)
     for x in factors:
      y=t//x
      stats['triples']+=1
      if (p+4*x*t)%z==0:hits.append((4,x,y,z))
      if (p*x+y)%z==0:hits.append((5,x,y,z))
      if (p*p+4*x*t)%z==0:hits.append((7,x,y,z))
 return sorted(hits),stats

def small(X,u,v):
 hits=[]
 for x in range(1,X//4+1):
  for y in range(1,X//(4*x)+1):
   for z in range(1,X//(4*x*y)+1):
    m=4*x*y*z
    P=residue(m,u,v)
    if (P+z)%(4*x*y):continue
    if (P+4*x*x*y+z)%m==0:hits.append((4,x,y,z))
    if (P*x+y)%z==0:hits.append((5,x,y,z))
    if (P*P+4*x*x*y)%z==0:hits.append((7,x,y,z))
 return sorted(hits)
if __name__=='__main__':
 if len(argv)==1:
  results=Counter()
  for u,v in ((2,15),(7,6),(8,9),(10,12),(3,2),(4,8),(1,1)):
   H,stats=verify(12000,u,v)
   assert H==small(12000,u,v)
   print(u,v,len(H),H[:1])
   results.update(f for f,*_ in H)
  assert set(results)=={4,5,7}
  print(results)
 else:
  X=int(argv[1]);H,stats=verify(X);print(X,stats,len(H),H[:3])
