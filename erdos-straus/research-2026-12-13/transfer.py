from dual import *
from math import gcd
from collections import Counter
def nr(p,x):
 return {int(r) for r in factorint(x) if pow(int(r),(p-1)//2,p)==p-1}
def shifts(p,q):return (p+q)//4,(p*q+1)//4
def solve(p,s):
 W=shifts(p,s)
 certs=[]
 for f in (1,2,6):
  for a,b,c,d in pairs(p,s,f):
   z=d if f==6 else a*b
   assert pow(z,(p-1)//2,p)==p-1
   certs.append((int(f==2),{int(r) for r,e in factorint(z).items() if e%2 and pow(int(r),(p-1)//2,p)==p-1}))
 return certs
C=Counter();P=Counter();E={}
for line in open('big.check'):
 p,s=map(int,line.split())
 V=shifts(p,s);Z=[nr(p,x) for x in V];certs=solve(p,s)
 assert certs
 tags=set()
 for q in range(3,s,4):
  W=shifts(p,q);R=[nr(p,x) for x in W]
  if not R[0]|R[1]:continue
  A=(s-q)//4;B=(q*s-1)//4
  for i in range(2):
   assert gcd(W[i],V[i])==gcd(W[i],A)
   assert gcd(W[i],V[1-i])==gcd(W[i],B)
   assert W[i]**2%B!=0
  shared=(R[0]|R[1])&(Z[0]|Z[1])
  same=any(R[i]&v for i,v in certs)
  cross=any(R[1-i]&v for i,v in certs)
  tag='same' if same else 'cross' if cross else 'shared-but-unused' if shared else 'none'
  tags.add(tag);C[tag]+=1
  E.setdefault(tag,(p,q,s,R,Z,shared))
  if shared:print('shared',p,q,s,shared,B,tag)
  if shared:assert all(A%r==0 or B%r==0 for r in shared)
 tag=next((k for k in ['same','cross','shared-but-unused','none'] if k in tags),'no earlier NR')
 P[tag]+=1
print(C,P,E)
