from pathlib import Path
from math import isqrt
from sympy import factorint,primerange,divisors,isprime
import sys

from families import triple
def early(p):
 return any(r%4==3 for n in ((p+1)//2,p+4) for r in factorint(n))
def witness(p,q,f):
 n=(p+q if f==1 else q*p+1)//4
 d={1:(1,1)}
 for r,t in factorint(n).items():
  r=int(r)
  for _ in range(t):
   for x,(A,B) in list(d.items()):
    d.setdefault(x*r%q,(A*r,B))
    d.setdefault(x*pow(r,-1,q)%q,(A,B*r))
   if q-1 in d:
    A,B=d[q-1]
    triple(p,f,(A,B,q))
    return q,f,A,B
def first(p,qs):
 for q in qs:
  for f in (1,2):
   w=witness(p,q,f)
   if w:return w
def direct(p,q,f):
 n=(p+q if f==1 else q*p+1)//4
 return any((x+y)%q==0 for x in divisors(n) for y in divisors(n//x))
def find(N):
 # Screen with necessary conditions. k=0 gives p=1 and is excluded.
 size=(N-1)//24+1
 s=bytearray(b'\1')*size
 for r in primerange(5,isqrt(N)+1):
  inv=pow(24,-1,r)
  k=(-inv)%r
  if 24*k+1==r:k+=r
  if k<size:s[k::r]=bytes((size-1-k)//r+1)
  if r>2000:continue
  bad=set()
  if r%4==3:bad.update([-1,-4])
  for q in (3,7):
   if pow(r,(q-1)//2,q)==q-1:bad.update([-q,-pow(q,-1,r)])
  for q in (11,23):
   if r==q:continue
   base=(q+1)//4
   if any((a+b*r)%q==0 for a in divisors(base) for b in divisors(base//a)):
    bad.update([-q,-pow(q,-1,r)])
  for a in bad:
   k=(a-1)*inv%r
   if k<size:s[k::r]=bytes((size-1-k)//r+1)
 print('after sieve',sum(s),flush=True)
 qs=[q for q in primerange(3,1000) if q%4==3]
 P=[]
 for k,x in enumerate(s):
  if k==0 or not x:continue
  p=24*k+1
  if early(p):continue
  w=first(p,qs)
  if w is None or w[0]>31:
   assert isprime(p)
   P.append((p,w))
 return P
if __name__=='__main__':
 N=int(sys.argv[1])
 P=find(N)
 print(len(P),P[:10])
 for q in (31,71,103,107,127,199,499):
  U=[p for p,w in P if not w or w[0]>q]
  print('beyond',q,len(U),U[:4])
 assert all(w for p,w in P)
 records=[];m=31
 for p,w in P:
  if w[0]>m:
   m=w[0]
   assert all(not direct(p,q,f) for q in primerange(3,m) if q%4==3 for f in (1,2))
   assert direct(p,m,w[1])
   records.append((p,w))
 print(records)
 Path('frontier-'+str(N)+'.txt').write_text('\n'.join(str((p,w)) for p,w in P))
