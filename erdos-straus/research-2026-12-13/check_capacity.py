from capacity import *
from sympy import primerange
from collections import defaultdict
def direct(q,W,u):
 D={int(x)%q for x in divisors(W)}
 good=any(int(z)%q==u for z in divisors(W*W))
 for H in subgroups(q):
  if len(H)<2:continue
  if cos(q,H,D,u):
   assert good
   return 'forced'
 if good:assert u!=-W%q
 return 'thin' if good else 'miss'
if __name__=='__main__':
 counts=Counter();thin=Counter();wrong=Counter()
 for q in range(3,56,4):
  for W in range(1,301):
   if gcd(W,q)>1:continue
   for u in {(-W)%q,-pow(4,-1,q)%q}:
    tag=direct(q,W,u)
    counts[tag]+=1
    if tag=='thin':thin[q]+=1
 print('general controls',counts,thin)
 for p in primerange(73,50001):
  if p%24!=1:continue
  for q in range(3,56,4):
   a=grade(p,q)
   if not a:wrong['miss']+=1
   elif max(a)[0]==1:wrong[q]+=1;assert {x[2] for x in a}=={6}
   else:wrong['forced']+=1
 print('small primes, all shifts',wrong)
 hard=Counter();hist=Counter()
 for l in open('big.check'):
  p,s=map(int,l.split())
  for q in range(3,s+1,4):
   a=grade(p,q)
   assert bool(a)==(q==s)
   if not a:continue
   h,g,f,W,u,info,n=max(a)
   hist[h]+=1
   if h==1:
    assert f==6 and all(x[2]==6 for x in a)
    print('thin',p,q,W,u,sorted({int(d%q) for d in divisors(W)}))
   if max(tests(p,q))[0]<3:hard[h]+=1
 print('first hits by largest coset',hist,'28 failures of core test',hard)
