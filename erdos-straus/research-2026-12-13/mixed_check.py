"""Independent small exhaustive enumeration, plus certified factor and ratio replay."""
from math import gcd,prod
from functools import lru_cache
from collections import Counter
from sympy import factorint
from mixed import records, corners
from f3_lift import residue
from sys import argv

def brute(u,v):
 # x <= y gives k(4Dx-1) <= u+v. Reverse once to cover x > y.
 out=set()
 for a,b,flip in ((u,v,False),(v,u,True)):
  for x in range(1,(u+v+1)//4+1):
   for D in range(1,(u+v+1)//(4*x)+1):
    for k in range(1,(u+v)//(4*D*x-1)+1):
     den=4*D*k*x-b
     if den<=0:continue
     y,rem=divmod(a*x+k,den)
     if rem or x>y or gcd(x,y)>1 or gcd(x*y,u*v)>1:continue
     X,Y=(y,x) if flip else (x,y)
     q=4*D*X*Y-1
     if gcd(q,u*v)>1:continue
     out.add((X,Y,D,k,q,4*D*X*k-v,4*D*Y*k-u))
 return out
def controls():
 counts=Counter()
 for u,v in ((3,5),(5,7),(7,9),(9,11),(11,13),(11,169),(121,13),(143,1),(1573,1),(1859,1)):
  B=brute(u,v)
  for r in range(1,u*v):
   if gcd(r,u*v)>1:continue
   got=set(records(u,v,r))
   assert got=={a for a in B if (a[4]+r)%(u*v)==0},(u,v,r,got,B)
   counts['hit' if got else 'miss']+=1
   for row in got:
    flags=tuple(a==b for a,b in zip(row[4:],corners(u,v,r)))
    counts[str(flags)]+=1
 assert counts['miss'] and counts['hit']
 print('direct controls',sorted(counts.items()))
@lru_cache(None)
def prime(p):
 if p<1000:
  assert p>=2 and all(p%j for j in range(2,p))
  return
 for r,e in factors(p-1):
  assert any(pow(g,p-1,p)==1 and gcd(pow(g,(p-1)//r,p)-1,p)==1 for g in range(2,1000))
@lru_cache(None)
def factors(n):
 F=[(int(p),int(e)) for p,e in factorint(n).items()]
 assert prod(p**e for p,e in F)==n
 for p,e in F:prime(p)
 return F
def signed(H):
 # One reduced pair for each valuation vector. Any solution divided
 # by a common factor has this form.
 a=[(1,1)]
 for p,e in factors(H):
  a=[(x*p**max(i,0),y*p**max(-i,0)) for i in range(-e,e+1) for x,y in a]
 return a
def replay(N):
 stats=Counter(); largest=0
 for k in range(3,N+1,2):
  for i in range(1,k):
   a,b=11**i,13**(k-i);R=a*b
   # CRT written separately from mixed.py
   P=(2+a*((15-2)*pow(a,-1,b)%b))%R
   assert P%a==2%a and P%b==15%b
   for u,v in ((a,b),(R,1)):
    for r in (P,pow(P,-1,R)):
     stats['cases']+=1
     for j,(M,c,A,B) in enumerate(((R,1,u,v),(u,v,u,1),(v,u,v,1))):
      if j==0: z=(-r)%M
      else:z=(-c*pow(r,-1,M))%M
      while z%4!=(-c)%4:z+=M
      assert 0<z<4*M
      h=(z+c)//4
      for p in (11,13):
       while h%p==0:h//=p
      largest=max(largest,h)
      assert gcd(h,z)==gcd(A*B,z)==1
      target=-B*h*pow(A,-1,z)%z if z>1 else 0
      for x,y in signed(h):
       stats['ratios']+=1
       if (h//y*x)%z!=target:continue
       assert (A*x+B*y)%z==0
       stats['provisional '+str(j)]+=1
       d=(A*x+B*y)//z
       X,Y,K=((x,y,d),(x,d,y),(d,x,y))[j]
       # gcd(x,y)=1 for reduced triples; verify direct congruences.
       D=(z+c)//(4*x*y)
       q=4*D*X*Y-1
       assert q*K==u*X+v*Y
       assert (q+r)%R or gcd(X*Y,R)>1 or gcd(X,Y)>1,(u,v,r,X,Y,D,q)
 print('maximum degree',N,'largest stripped product',largest)
 print('certified primes',prime.cache_info().currsize,'stats',sorted(stats.items()))
if __name__=='__main__':
 if len(argv)==1:controls()
 else:replay(int(argv[1]))
