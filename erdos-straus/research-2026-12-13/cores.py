from fresh import *
from math import prod,isqrt
from sympy import totient, divisors
def core(p,q):
 best=100; items=[]
 for f in (1,2,6):
  W=(q*p+1)//4 if f==2 else (p+q)//4
  target=(-W if f==1 else -pow(4,-1,q))%q
  for a,b,c,d in pairs(p,q,f):
   l=prod(int(r) for r,e in factorint(d).items() if e%2)
   t=a*isqrt(d//l)
   assert l*t*t==a*a*d and W%(l*t)==0 and (l*t*t-target)%q==0
   k=len(factorint(l))
   if k<best:items=[];best=k
   if k==best:items.append((f,l,t,target))
 for f,l,t,v in items:
  assert len({a%q for a in divisors(l)})==2**best<=totient(q)
 return best,items
if __name__=='__main__':
 C=Counter(); ex={}; fresh=Counter()
 for line in open('big.check'):
  p,q=map(int,line.split())
  k,V=core(p,q); C[k]+=1;ex.setdefault(k,(p,q,V[:3]))
  if k==1:
   fresh[any(not square(p,l) and all((p+j)%l and (p*j+1)%l for j in range(3,q,4)) for f,l,t,v in V)]+=1
 print(C,ex,fresh)
 for p,q in ((56854162201,35),(80847856489,43)):print(p,core(p,q))
 # Independent direct enumeration of all divisors of W², grouped by target residue.
 overall=Counter();failures=0;controlled=0
 for line in open('big.check'):
  p,q=map(int,line.split())
  k,V=core(p,q)
  minimum=100
  for f in (1,2,6):
   W=(p*q+1)//4 if f==2 else (p+q)//4
   target=(-W if f==1 else -pow(4,-1,q))%q
   for z in divisors(W*W):
    if z%q!=target:continue
    minimum=min(minimum,sum(e%2 for e in factorint(z).values()))
  assert minimum==k
 for q in range(3,56,4):
  for W in range(1,301):
   if gcd(W,q)!=1:continue
   bytarget={}
   for z in divisors(W*W):
    L=prod(r for r,e in factorint(z).items() if e%2)
    k=len(factorint(L));u=z%q
    bytarget[u]=min(k,bytarget.get(u,100))
    if len({d%q for d in divisors(L)})<2**k:controlled+=1
   assert all(2**k<=totient(q) for k in bytarget.values())
   failures+=int(totient(q))-len(bytarget)
   overall.update(bytarget.values())
 assert controlled and failures
 print('all targets',overall,'unattainable',failures,'nonminimal collisions',controlled)
