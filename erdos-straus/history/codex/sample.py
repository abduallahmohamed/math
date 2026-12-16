from research_paths import CLAUDE, SNAPSHOT
from frontier import *
src=CLAUDE
qs=[q for q in primerange(3,1000) if q%4==3]
for window in ['1e11','w1e13','w1e15','w1e17','1e18']:
 S=sorted([tuple(map(int,s.split())) for s in open(src/f'kscan_{window}.blocks')],reverse=True)[:500]
 m=0
 for k,p in S:
  if early(p):continue
  w=first(p,qs)
  if w and w[0]>m:
   m=w[0]
   if m>107:
    assert isprime(p)
    assert all(not direct(p,q,f) for q in qs if q<m for f in (1,2))
    print(window,k,p,w,flush=True)
  assert w
 print(window,len(S),m,flush=True)
