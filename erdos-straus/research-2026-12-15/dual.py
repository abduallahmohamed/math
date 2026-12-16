from frontier import *
from collections import Counter
from math import gcd
def pairs(p,q,f):
 n=(q*p+1)//4 if f==2 else (p+q)//4
 for a in divisors(n):
  for b in divisors(n//a):
   if f==1 and (a+b)%q==0:
    yield (a,b,(a+b)//q,n//(a*b))
   if f==2 and (a+b)%q==0:
    yield (a,b,(a+b)//q,n//(a*b))
   if f==6 and (a+p*b)%q==0:
    yield (b,(p*b+a)//q,a,n//(a*b))
def dual(p,a,b,c,d):
 assert (a+b)%c==0 and 4*a*b*c*d==p*(a+b)+c
 q=(a+b)//c
 u=4*a*c*d-p
 v=4*b*c*d-p
 assert min(q,u,v)>0 and q%4==u%4==v%4==3
 assert q*u==4*a*a*d+1 and q*v==4*b*b*d+1 and u*v==p*p+4*c*c*d
 assert triple(p,2,(a,b,q))==triple(p,6,(a,d,u))==triple(p,6,(b,d,v))
 assert min(u,v)<=p
 return q,u,v
def evaluate():
 types=Counter(); both=Counter();ex=[]; low=0
 for line in open('big.check'):
  p,q=map(int,line.split())
  S=set()
  for f in [1,2,6]:
   for a,b,c,d in pairs(p,q,f):
    S.add(f)
    if f==1:continue
    k,u,v=dual(p,a,b,c,d)
    assert min(k,u,v)==q
    if q>=51:ex.append((p,f,(a,b,c,d),(k,u,v)))
  types[tuple(sorted(S))]+=1
  assert S
  if q>=51:print(p,q,S)
  for t in range(3,q+1,4):
   N=(p+t)//4; M=(p*t+1)//4
   fn=any(pow(int(r),(p-1)//2,p)==p-1 for r in factorint(N))
   fm=any(pow(int(r),(p-1)//2,p)==p-1 for r in factorint(M))
   if fn or fm:
    both[t]+=1
    if t==q:low+=1
    break
  else:raise AssertionError(p)
 print('first successful families',types,'first nonresidue',both,'sharp',low)
 print('witnesses',ex[:10])
 B=Counter()
 for p in primerange(25,10001):
  if p%24!=1:continue
  for q in range(3,min(56,p),4):
   for f in (2,6):
    V=set()
    for a,b,c,d in pairs(p,q,f):
     k,u,v=dual(p,a,b,c,d)
     V.add(a*a*d)
     assert (k if f==2 else u)==q
     B[f]+=1
    n=(p*q+1)//4 if f==2 else (p+q)//4
    assert V=={x for x in divisors(n*n) if (4*x+1)%q==0}
 print('small controls',B)
if __name__=='__main__':evaluate()
