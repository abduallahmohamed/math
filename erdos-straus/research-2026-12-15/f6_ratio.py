"""Independent F6 exclusion by a single divisor target modulo R*t, or direct testing of h."""
from math import gcd
from functools import lru_cache
from collections import Counter
from sys import argv
from sympy import divisors

@lru_cache(20000)
def divs(n):return tuple(map(int,divisors(n)))
def check(K,A=2,B=15):
 cnt=Counter();found=set()
 a=1;i=0
 while 4*a<=K:
  b=1;j=0
  while 4*a*b<=K:
   R=a*b;L=K//(4*R)
   P=(A+a*((B-A)*pow(a,-1,b)%b))%R
   # If P is 1 on either exceptional prime, t may not be a unit.
   if R>1:assert gcd(P*(P-1),R)==1
   def combine(h,r):
    return 1+4*h*((r-1)*pow(4*h,-1,R)%R)
   if R>1:
    q=4*R-combine(1,P);w=4*R-combine(1,pow(P,-1,R))
   for i0 in range(i+1):
    for j0 in range(j+1):
     if (i0+j0)%2==0:continue
     d=11**i0*13**j0;c=R//d;U=R*c
     if q*w>4*U*L*L+1:
      cnt['size']+=1;continue
     T=U*(q+w+2)//(q*w-1)
     if T>=4*L:
      cnt['direct']+=1
      for h in range(1,L+1):
       if gcd(h,143)>1:continue
       m=4*h*R
       for r in (P,pow(P,-1,R)):
        f=m-combine(h,r)
        x0=(-pow(m*c,-1,f))%f
        if x0<=h and any(x%f==x0 for x in divs(h)):found.add((R,c,h,f))
     else:
      cnt['ratio']+=1
      for t in range((-U)%4,T+1,4):
       if gcd(t,R)!=1:continue
       H=(U+t)//4
       # e=H*z/k divides H^2. e=-H mod t and -HP mod R.
       M=R*t;target=(t*((1-P)*H*pow(t,-1,R)%R)-H)%M
       cnt['targets']+=1
       if H*H//M<50:
        match=any((H*H)%e==0 for e in range(target,H*H+1,M))
       else:
        match=any(e%M==target for e in divs(H*H))
       if match:found.add((R,c,t,target))
   b*=13;j+=1
  a*=11;i+=1
 return cnt,found
if __name__=='__main__':
 for u,v,K in ((7,6,500000),(8,9,500000),(2,15,int(argv[1]))):
  cnt,hits=check(K,u,v)
  print('profile',u,v,'X',K,cnt,'potential matches',len(hits),sorted(hits)[:4],flush=True)
