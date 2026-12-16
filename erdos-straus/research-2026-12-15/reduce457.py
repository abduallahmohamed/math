"""Check each case of the F4/F5/F7 reduction directly against the original families."""
from math import gcd
from collections import Counter
from last_three import small
from f3_lift import residue
from dual import triple

def part(n):
 z=1
 for r in (11,13):
  while n%r==0:n//=r;z*=r
 return z
def reduce(f,a,b,q,u,v):
 m=4*a*b*q
 p=residue(m,u,v)+3*m
 assert gcd(p,m)==1
 triple(p,f,(a,b,q))
 # F5 permits cancellation of common factors. Keep p unchanged.
 if f==5:
  g=gcd(a,b);a//=g;b//=g
  triple(p,f,(a,b,q))
 R=part(a*b);w=part(q)
 assert gcd(R,w)==1 and (p+q)%(4*a*b)==0
 if w==1:
  target=1 if f==5 else 6
  assert p%q==1
  triple(p,target,(a,b,q))
  return f,target
 if R==1:
  D=(q+1)//(4*a*b)
  assert D*4*a*b==q+1 and f!=7
  par=(a,D,b) if f==4 else (b,a,D)
  triple(p,3,par)
  return f,3
 assert (R%11==0 and w%13==0) or (R%13==0 and w%11==0)
 return f,0
if __name__=='__main__':
 S=Counter()
 for u,v in ((7,6),(8,9),(10,12),(3,2),(4,8),(2,3),(7,5),(4,3),(6,10),(2,10)):
  for row in small(36000,u,v):S[reduce(*row,u,v)]+=1
 print('original, target (0 denotes split), count',sorted(S.items()))
 assert all(S[k] for k in ((4,3),(5,3),(4,6),(5,1),(7,6)))
