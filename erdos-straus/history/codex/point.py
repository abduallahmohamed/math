from research_paths import CLAUDE as src
from math import prod
from sympy import factorint,primerange,isprime,divisors
from pathlib import Path
import sys
from families import triple,entries
P=[int(p) for p in primerange(25,int(sys.argv[1]) if len(sys.argv)>1 else 10**6) if p%24==1]
def factors(n):return [int(r) for r,e in factorint(n).items() for _ in range(e)]
def hit(p,q,f):
 n=(p+q if f==1 else q*p+1)//4
 L=factors(n)
 h=(q-1)//2
 a=sum(1 for r in L if r%q!=1 and pow(r,h,q)==1)
 b=sum(1 for r in L if pow(r,h,q)==q-1)
 pred=b>0 and (any(r%q==q-1 for r in L) or h==1 or (isprime(h) and 2*a+b-(b%2==0)>=h-1))
 d={1:(1,1)}
 for r in L:
  for x,(A,B) in list(d.items()):
   d.setdefault(x*r%q,(A*r,B))
   d.setdefault(x*pow(r,-1,q)%q,(A,B*r))
  if q-1 in d:break
 if q-1 in d:
  A,B=d[q-1]
  assert n%(A*B)==0 and b>0
  t=triple(p,f,(A,B,q))
  if p in (16921,1282009,8803369) and q in (31,71,107):print('witness',p,f,A,B,q,t)
 else:assert not pred,(p,q,f,L)
 if p<10000 and q<50:assert (q-1 in d)==any((u+v)%q==0 for u in divisors(n) for v in divisors(n//u))
 return pred,q-1 in d
for q in primerange(5,2500):
 if q%12!=5:continue
 targets={(-3)%q,(-pow(3,-1,q))%q}
 used={r%q for r,f,a in entries(3*q) if f==3 and r%3==1}
 assert bool(used&targets)==(q==5)
 assert targets<={r%q for r,f,a in entries(4*q) if f==6 and r%4==1}
print('initial',len(P))
def early(p,i):
 for r in factors((p+1)//2 if i==0 else p+4):
  if r%4==3:
   t=(r+1)//4
   triple(p,3,(1,1,t) if i==0 else (1,t,1))
   return True
 return False
for i in range(2):
 P=[p for p in P if not early(p,i)]
 print(len(P))
U=P[:]
for q in primerange(3,501):
 if q%4!=3:continue
 for f in (1,2):
  H={p:hit(p,q,f) for p in U}
  U=[p for p in U if not H[p][0]]
  P=[p for p in P if not H[p][1]]
  if q<=107 or q in (199,499):print(q,f,'sufficient',len(U),'exact',len(P),P[:3])
print('remaining',len(U),len(P),P[:3])
