from math import prod,gcd
from itertools import combinations
from functools import lru_cache
from collections import Counter,defaultdict
from sympy import divisors,factorint
from dual import pairs
@lru_cache(None)
def squares(q):
 return frozenset(x*x%q for x in range(1,q) if gcd(x,q)==1)
def generated(q,V):
 H={1}
 for x in V:
  U={1};y=x
  while y!=1:
   U.add(y)
   y=y*x%q
  H={u*v%q for u in U for v in H}
 return H
@lru_cache(None)
def pool(q,R):
 powers=[int(r*r%q) for r,e in factorint(R).items() for _ in range(e)]
 T={1}
 for x in powers:T|={x*t%q for t in T}
 H=generated(q,powers)
 assert T<=H<=squares(q)
 return T,H
def tests(p,q):
 for wno,W in enumerate(((p+q)//4,(p*q+1)//4)):
  rs=sorted(factorint(W))
  fr=([(1,-W%q),(6,-pow(4,-1,q)%q)] if wno==0 else [(2,-pow(4,-1,q)%q)])
  for f,u in fr:
   for k in range(len(rs)+1):
    valid=[]
    for A in combinations(rs,k):
     L=prod(A)
     x=u*pow(L,-1,q)%q
     if x in squares(q):valid.append((L,x))
    if valid:
     assert k<=len(factorint(q))
     for L,x in valid:
      R=W//L
      T,H=pool(q,R)
      code= 5 if T==squares(q) else 4 if T==H and x in H else 3 if x in T else 2 if x in H else 1
      yield code,f,k,L,x,R,len(T),len(H),len(squares(q))
     break
def scan():
 C=Counter();Y=Counter();examples={};P=Counter();ex={}
 for line in open('big.check'):
  p,s=map(int,line.split())
  for q in range(3,s+1,4):
   if q!=s and q<11:continue
   best=max(tests(p,q),default=(0,))
   c=best[0]
   assert c<3 or q==s
   if q==s:
    C[c]+=1;examples.setdefault(c,(p,s,best))
    if c<3:
     print('larger core needed',p,q,best)
   else:
    Y[c]+=1
    ex.setdefault(c,(p,q,best))
 print('first hits',C,examples)
 print('misses starting at 11',Y,ex)
if __name__=='__main__':scan()
