from root_case import *
from math import prod
from sympy import totient
def verify(q,W,L,x,T):
 # x = u / L; L chosen with minimal omega among winning cores.
 H=squares(q)
 A=[int(a%q) for a in divisors(L)]
 assert len(A)==len(set(A))
 V={a*pow(b,-1,q)%q for a in A for b in A}&H
 assert x in T and T&{x*v%q for v in V}=={x}, (q,W,L,x,T,V)
 assert len(T)+len(V)<=len(H)+1
 assert len(A)<=(totient(q)//len(H))*len(V)
 return len(A),len(V),len(H)-len(T)
def allcores(q,W):
 rs=list(factorint(W))
 for k in range(len(rs)+1):
  for A in combinations(rs,k):
   L=prod(A)
   T=pool(q,W//L)[0]
   for x in T:yield k,L,x,T
def grade(p,q):
 ans=[]
 for f in (1,2,6):
  W=(p*q+1)//4 if f==2 else (p+q)//4
  u=(-W if f==1 else -pow(4,-1,q))%q
  ok=[(k,L,x,T) for k,L,x,T in allcores(q,W) if L*x%q==u]
  assert bool(ok)==bool(list(pairs(p,q,f)))
  if not ok:continue
  k=min(i[0] for i in ok)
  for j,L,x,T in ok:
   if j==k:
    size,v,gap=verify(q,W,L,x,T)
    ans.append((k,f,L,x,size,v,gap))
 return ans
if __name__=='__main__':
 counts=Counter(); controls=Counter(); e={}
 for line in open('big.check'):
  p,s=map(int,line.split())
  for q in range(3,s+1,4):
   if q<s:
    assert not any(any(True for _ in pairs(p,q,f)) for f in (1,2,6))
    continue
   a=grade(p,s)
   old=max(tests(p,s))
   assert bool(a)
   if old[0]<3:
    counts['needs extra']+=1
    e.setdefault('extra',(p,s,old,a[:3]))
   c=min(t[0] for t in a)
   best=[t for t in a if t[0]==c]
   if all(t[5]>1 for t in best):counts['forced omissions']+=1
   if c>len(factorint(s)):counts['above rank']+=1
   if all(t[5]+0==t[6]+1 and t[5]>1 for t in best):
    counts['tight']+=1
    e.setdefault('tight',(p,s,best[:3]))
 print(counts,e)
 for q in range(3,56,4):
  for W in range(1,301):
   if gcd(W,q)!=1:continue
   opt={}
   for k,L,x,T in allcores(q,W):
    u=L*x%q
    if u not in opt:opt[u]=k
    if k==opt[u]:
     a,v,g=verify(q,W,L,x,T)
     controls['min']+=1
     if v>1:controls['strict']+=1
     if v>1 and g==v-1:controls['tight']+=1
    else:
     A=divisors(L)
     V={int(a)*pow(int(b),-1,q)%q for a in A for b in A}&squares(q)
     if len(A)==len(set(a%q for a in A)) and len(T)+len(V)>len(squares(q))+1:controls['rejected beyond old lemma']+=1
 print(controls)
