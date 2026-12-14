from frontier import *
from collections import Counter
def direct_3(p,q):
 for f,n in enumerate(((p+q)//4,(p*q+1)//4),1):
  for a in divisors(n):
   for b in divisors(n//a):
    if (a+b)%q==0:return (f,a,b,q),triple(p,f,(a,b,q))
    if f==1 and (a+p*b)%q==0:
     return (6,b,n//(a*b),q),triple(p,6,(b,n//(a*b),q))
def record(p):
 assert isprime(p) and p%24==1 and not early(p)
 for q in range(3,512,4):
  w=direct_3(p,q)
  if w:return q,w
 raise ValueError(p)
if __name__=='__main__':
 P=[tuple(map(int,l.split())) for l in open('big.check')]
 assert P==sorted(set(P))
 assert [p for p in P if p[0]<=3000000000]==[tuple(map(int,l.split())) for l in open('small.check')]
 for p,c in P:
  q,w=record(p)
  assert q==c
  if q>=51: print(p,c,w)
 print('counts',Counter(c for p,c in P))
 for N in [10**8,10**9,3*10**9,10**10,10**11]:
  print(N,[sum(p<=N and c>j for p,c in P) for j in (31,35,39,43,47,51,55)])
 for p in primerange(25,5001):
  if p%24==1 and not early(p):assert record(p)[0]<=31
 print('exact verification passed')
