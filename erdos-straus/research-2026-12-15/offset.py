"""F6 reconstructions using a shifted square, with arbitrary prime inputs."""
from dual import triple,divisors,factorint,primerange
from math import gcd,prod,isqrt
from collections import Counter,defaultdict
from functools import lru_cache
from sympy.ntheory.residue_ntheory import sqrt_mod_iter

def invert(p,a,c,d,t,e):
 R=c*d;U=c*R
 assert a%4==p%4==1 and a>0 and t>0 and (a*U+t)%4==0
 assert R%2 and gcd(p*(p-a),R)==gcd(t,a*R)==1
 H=(a*U+t)//4
 assert H*H%e==0 and (e+a*H)%t==0 and (e+p*H)%R==0
 g=gcd(e,H);z=e//g;k=H//g
 assert H%(z*k)==(z+a*k)%t==0
 x=(z+a*k)//t;y=H//(z*k)
 q=4*x*y*z-a
 assert k*q==z+a*U*x and q>0 and (4*x*y*k-1)%a==0
 assert (z+p*k)%R==0 and (p+q)%R==0
 w=(4*x*y*k-1)//a
 assert q*w==4*U*x*x*y+1
 out=[]
 for l in divisors(y):
  if y%(l*l) or (p-a)%(4*x*y//l):continue
  B=c*l*x;D=d*y//(l*l)
  assert gcd(x*y,R)==1
  triple(p,6,(B,D,q))
  out.append((B,D,q))
 return out

def encode(p,B,D,q,a,c,d):
 # Given h=BD/(cd), with 4h | p-a and gcd(p-a,cd)=1.
 R=c*d;U=c*R
 x=B//c;y=D//d;h=x*y
 assert B==c*x and D==d*y and gcd(a,q)==1
 assert (p-a)%(4*h)==0 and gcd(p*(p-a),R)==1
 assert (p+q)%(4*B*D)==0 and (4*B*B*D+1)%q==0
 w=(4*B*B*D+1)//q
 assert (q+a)%(4*h)==(a*w+1)%(4*h)==0
 z=(q+a)//(4*h);k=(a*w+1)//(4*h)
 H=y*z*k;t=4*H-a*U
 assert x*t==z+a*k and gcd(t,a*R)==1
 e=H*z//k
 assert (B,D,q) in invert(p,a,c,d,t,e)
 return t,e

def split(n,v):
 while (g:=gcd(n,v))>1:n//=g
 return n
def small(p,B,D,q,a):
 if gcd(q,a)!=1:return
 c=split(B,p-a);d=split(D,p-a)
 if (p-a)%(4*(B//c)*(D//d)):return
 return (c,d,*encode(p,B,D,q,a,c,d))

def canonical(p,B,D,q):
 # Move every square prime power into h. Select the least unit root avoiding q.
 def nr(n):return prod(int(r**j) for r,j in factorint(n).items() if pow(int(r),(p-1)//2,p)==p-1)
 c=nr(B);d=nr(D);R=c*d;h=B*D//R
 assert R>1 and pow(d,(p-1)//2,p)==p-1
 # Each root modulo 4h has a representative among 1,...,2h.
 roots=sorted({int(r)%(2*h) for r in sqrt_mod_iter(p,4*h)})
 for b in range(q):
  for r in roots:
   s=r+2*h*b
   if gcd(s,q)==1:
    a=s*s
    return a,c,d,*encode(p,B,D,q,a,c,d)
 raise AssertionError('no root')

@lru_cache(None)
def entries(n):
 return [(int(B),n//B,int(q)) for B in divisors(n) for q in divisors(4*n*B+1) if q%4==3]
def dataset(P,M):
 out=defaultdict(list)
 for n in range(1,M//4+1):
  group=defaultdict(list)
  for p in P:group[p%(4*n)].append(p)
  for B,D,q in entries(n):
   for p in group.get((-q)%(4*n),()):
    if p>4*n:out[p].append((B,D,q))
 return out
def run(P,M):
 A=dataset(P,M)
 C=Counter();E={};Z=Counter();N=Counter()
 for p in sorted(A):
  results=set();allroots=[]
  for B,D,q in A[p]:
   a,c,d,t,e=canonical(p,B,D,q)
   allroots.append(isqrt(a))
   Z['rows']+=1
   if gcd(c*d,a)!=1:Z['root shares R']+=1
   for j in (1,3,5,7,9,11,13,15):
    rec=small(p,B,D,q,j*j)
    if rec:
     results.add(j)
     E.setdefault(j,(p,B,D,q,rec))
     break
  k=min(results,default=0)
  C[k]+=1
  if k!=1:E.setdefault(('first',k),(p,A[p][0],min(allroots),[(row,j,small(p,*row,j*j)) for row in A[p] for j in [k] if j and small(p,*row,j*j)][:1]))
  N[min(allroots)]+=1
 print('primes',len(P),'bound',M,'with F6',len(A),'by first small offset root',sorted(C.items()))
 print('canonical',Z,'minimum roots up to 15',sum(v for r,v in N.items() if r<=15),'max',max(N,default=None))
 for k in sorted(C):
  if k!=1:print('example',k,E['first',k])
if __name__=='__main__':
 run([p for p in primerange(601,30000) if p%24==1],600)
 run([int(l.split()[0]) for l in open('big.check')],5000)
