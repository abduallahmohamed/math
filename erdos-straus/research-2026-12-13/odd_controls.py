from odd_check import *
from sympy import primerange
totals=Counter()
example=None
for p in primerange(73,50001):
 if p%24!=1:continue
 for q in range(3,56,4):
  stages=[False]*4
  for W,aux in [((p+q)//4,p),((p*q+1)//4,0)]:
   for i,got in enumerate(flags(q,blocks(q,W,aux))):stages[i]|=got
  hit=any(next(pairs(p,q,f),None) for f in (1,2,6))
  assert hit==stages[3] and (not any(stages[:3]) or hit)
  totals[tuple(stages)]+=1
  if hit and not stages[2] and example==None:
   example=p,q
print('prime controls',totals,'example',example)
if example:
 p,q=example
 for f in (1,2,6):
  w=next(pairs(p,q,f),None)
  if w:
   a,b,c,d=w
   print(p,q,f,w,triple(p,f,(a,d,q) if f==6 else (a,b,q)))
