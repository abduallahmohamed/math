from common import *
from fractions import Fraction
from sympy import primerange
def phasecheck():
 counts=Counter();ex={};cases=Counter();diff=Counter()
 for line in open('big.check'):
  p,s=map(int,line.split());d={};seen=set()
  for q in range(3,s,4):
   o,C=phases(q)
   for j,(active,strong,_,h,scores) in enumerate(evaluate(p,q)):
    assert h==0 and strong
    for v in scores:
     if abs(v*len(C)-1)<1.e-8:diff[q]+=1
    W=[(p+q)//4,(p*q+1)//4][j]
    for r in factorint(W):
     d.setdefault(r,[]).append((q,j,{Fraction(C[i][r%q],o) for i in active},{Fraction(C[i][r%q],o) for i in strong}))
  for r,A in d.items():
   for a,b in combinations(A,2):
    if a[0]==b[0]:continue
    k='no agreement' if not a[2]&b[2] else 'weak only' if not a[3]&b[3] else 'agree'
    counts[k]+=1;seen.add(k)
    if k!='agree':ex.setdefault(k,(p,r,a,b))
  cases.update(seen)
 print('shared prime comparison',counts,cases,ex)
 print('threshold near-ties',diff)
def v2(n):
 return (n&-n).bit_length()-1
def factors(q):
 F=factorint(q)
 if len(F)!=2:return
 a,b=sorted((int(r**e) for r,e in F.items()),key=lambda x:x%4,reverse=True)
 if a%4!=3 or b%4!=1:return
 u,v=[len(units(x)) for x in (a,b)]
 if gcd(u,v)!=2:return
 return a,b,v2(v)
def type2(q,r):
 a,b,B=factors(q)
 if pow(r,2**B,q)!=1:return
 x=int(r%a!=1)
 assert r%a==(-1)**x%a
 m=next(i for i in range(B+1) if pow(r,2**i,b)==1)
 return x,m
def blocked(q,R):
 if q-1 in R:return True
 types={type2(q,r) for r in R}
 if (0,1) not in types:return False
 return any((1,m) in types and all((0,j) in types for j in range(1,m+1)) for m in range(factors(q)[2]+1))
def covers(q):
 # Enumerate all minimal collections of distinct character-zero masks.
 o,C=phases(q)
 masks=defaultdict(list)
 for r in sorted(units(q)-{q-1}):
  m=sum(1<<i for i,c in enumerate(C) if c[r]==o//2)
  if m:masks[m].append(r)
 sets={frozenset()}
 for i in range(len(C)):
  M=[m for m in masks if (m>>i)&1]
  old=sets;sets=set()
  for group in old:
   if group.intersection(M):sets.add(group)
   else:sets.update(group|{m} for m in M)
  sets={s for s in sets if not any(t<s for t in sets)}
 for group in sets:
  for R in product(*(masks[m] for m in sorted(group))):
   assert blocked(q,R),(q,R)
   assert not any(blocked(q,R[:i]+R[i+1:]) for i in range(len(R)))
   assert any(prod(T)%q==q-1 for k in range(len(R)+1) for T in combinations(R,k))
 assert len(sets)==factors(q)[2]
 return sorted(len(group) for group in sets)
def controls():
 n=Counter();E={}
 for q in range(3,200,4):
  if factors(q):
   print('q, components, minimal cover sizes',q,factors(q),covers(q))
 for dataset in ('hard','small'):
  P=([tuple(map(int,l.split())) for l in open('big.check')] if dataset=='hard' else [(p,56) for p in primerange(73,50001) if p%24==1])
  for p,s in P:
   for q in range(3,s,4):
    a,b=evaluate(p,q)
    if a[3] or b[3]:continue
    assert not any(next(pairs(p,q,f),None) for f in (1,2,6))
    R=sum(columns(p,q),[])
    if factors(q):
     assert blocked(q,R)==(not a[0]&b[0])
    else:
     assert len(factorint(q))==1
     assert a[0]&b[0]
    if not a[0]&b[0]:
     n[dataset,q]+=1;E.setdefault(q,(p,R))
 print(n,E)
if __name__=='__main__':phasecheck();controls()
