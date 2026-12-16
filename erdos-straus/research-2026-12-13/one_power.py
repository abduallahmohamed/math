"""Check the F1/F2 reciprocal-shift argument on single-prime components."""
from math import gcd, isqrt
from sympy import divisors, primerange
def check(u,c):
 # k bounded by 4 k^2 - 2 k <= u, including equality.
 K=(1+isqrt(1+4*u))//4
 assert 4*K*K-2*K<=u<4*(K+1)**2-2*(K+1)
 lower_t=1 if u%4==3 else 3
 W=(2*u+2*K)//lower_t
 mins=[]
 for a in (c,pow(c,-1,u)):
  w=(-a)%u
  while w%4!=3:w+=u
  mins.append(w)
 return W,mins
def direct(u,c):
 # Enumerate ordered k <= y via t*w=u+4*D*k^2.
 hits=[]
 for k in range(1,(1+isqrt(1+4*u))//4+1):
  for D in range(1,(u+2*k)//(4*k*k)+1):
   N=u+4*D*k*k
   for w in divisors(N):
    t=N//w
    if (w+1)%(4*D*k) or (t+u)%(4*D*k):continue
    x=(w+1)//(4*D*k);y=(t+u)//(4*D*k)
    if k>y or gcd(x*y,u)>1:continue
    q=4*D*x*y-1
    assert q*k==u*x+y and q*w==4*D*u*x*x+1
    if (w+c)%u and (w*c+1)%u:continue
    hits.append((u,c,q,w,k,D,x,y))
 return hits
if __name__=='__main__':
 for r,c in ((11,2),(13,15)):
  for e in range(1,202,2):
   u=r**e; W,mins=check(u,c)
   if r==11:assert mins==[3*u-2,(5*u-1)//2]
   else:assert mins[0]==2*u-15 and mins[1]>=(22*u-1)//15
   assert min(mins)>W
   if e<=3:
    assert not direct(u,c)
    print('excluded',r,e,'upper',W,'least options',mins)
 print('odd powers tested per prime',101)
 for r in (11,13):
  surviving=[]
  for c in range(1,r):
   z=direct(r,c)
   if z:
    surviving.append(c)
    W,mins=check(r,c)
    assert min(mins)<=W
    for u,a,q,w,k,D,x,y in z:
     assert (q+a)%u==0 or (q*a+1)%u==0
  assert surviving
  print('positive controls at',r,'allowed residues with witnesses',surviving)
