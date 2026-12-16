"""Symmetric square offsets for F6, direct reconstruction and reverse enumeration."""
from offset import dataset,split
from dual import triple,primerange,divisors
from math import gcd,isqrt
from collections import Counter,defaultdict
from functools import lru_cache
from sys import argv

@lru_cache(16384)
def divisors2(h):return tuple(map(int,divisors(h*h)))
def reconstruct(p,a,b,c,d,t,e):
 R=c*d;U=c*R
 assert a%4==b%4==p%4==1 and min(t,a,b,c,d)>0 and gcd(a,b)==1
 assert gcd(R,p*(b*p-a))==gcd(t,a*b*R)==1 and (a*b*U+t)%4==0
 H=(a*b*U+t)//4
 assert H*H%e==0 and (b*e+a*H)%t==0 and (e+p*H)%R==0
 g=gcd(H,e);z=e//g;k=H//g
 assert H%(z*k)==(b*z+a*k)%t==0
 x=(b*z+a*k)//t;y=H//(z*k)
 assert (4*x*y*z-a)%b==(4*x*y*k-b)%a==0
 q=(4*x*y*z-a)//b;w=(4*x*y*k-b)//a
 assert k*q==z+a*U*x and (p+q)%R==0 and q*w==4*U*x*x*y+1
 out=[]
 for l in divisors(y):
  if y%(l*l) or (b*p-a)%(4*x*y//l):continue
  B=c*l*x;D=d*y//(l*l)
  assert gcd(x*y,R)==1 and (p+q)%(4*B*D)==0
  triple(p,6,(B,D,q))
  out.append((B,D,q))
 return out

def offsets(J):
 return [(i,j) for i in range(1,J+1,2) for j in range(1,J+1,2) if gcd(i,j)==1]

def forward(P,M,J,T):
 out=defaultdict(set);stats=Counter()
 for R in primerange(5,M//4+1):
  tab=defaultdict(list)
  for p in P:
   if pow(p,(R-1)//2,R)==R-1:tab[p%R].append(p)
  if not tab:continue
  for i,j in offsets(J):
   a,b=i*i,j*j
   for t in range((-a*b*R)%4,T+1,4):
    if gcd(t,a*b*R)!=1:continue
    H=(a*b*R+t)//4; stats['targets']+=1
    inv=pow(H,-1,R)
    for e in divisors2(H):
     stats['divisors']+=1
     if (b*e+a*H)%t:continue
     r=-e*inv%R
     for p in tab.get(r,()):
      stats['before offset check']+=1
      V=reconstruct(p,a,b,1,R,t,e)
      if not V:stats['no compatible scaling']+=1
      elif all(4*B*D>M for B,D,q in V):stats['over bound']+=1
      for B,D,q in V:
       if 4*B*D<=M:out[p].add((i,j,t,e,B,D,q))
 return out,stats

def reverse(P,M,J,T):
 out=defaultdict(set)
 for p,L in dataset(P,M).items():
  for B,D,q in L:
   w=(4*B*B*D+1)//q
   for i,j in offsets(J):
    a,b=i*i,j*j
    if gcd(a,q)!=1 or gcd(b,w)!=1:continue
    c=split(B,b*p-a);d=split(D,b*p-a)
    if c!=1 or d<5 or not all(d%r for r in range(2,isqrt(d)+1)):continue
    h=B*D//d
    if (b*p-a)%(4*h):continue
    t,r=divmod(b*b*q+a*a*w+2*a*b,4*B*h)
    assert not r
    if t>T:continue
    z=(b*q+a)//(4*h);k=(a*w+b)//(4*h)
    e=(a*b*d+t)*z//(4*k)
    out[p].add((i,j,t,e,B,D,q))
 return out

def run(P,M,J,T):
 A,S=forward(P,M,J,T)
 B=reverse(P,M,J,T)
 assert dict(A)==dict(B)
 print('N M J T',len(P),M,J,T,S)
 print('matched primes',len(A),'witness tuples',sum(map(len,A.values())))
 for budget in sorted({1,3,5,7,9,J}):
  if budget>J:continue
  print('budget',budget,'numerator only, either, both, product limited',
    *[sum(any(test(i,j) for i,j,*_ in L) for L in A.values()) for test in
     (lambda i,j:i<=budget and j==1, lambda i,j:max(i,j)<=budget and min(i,j)==1,
      lambda i,j:max(i,j)<=budget,lambda i,j:i*j<=budget)])
 for p,L in sorted(A.items()):
  if not any(j==1 for i,j,*_ in L):
   i,j,t,e,B,D,q=min(L)
   print('gain',p,min(L),triple(p,6,(B,D,q)));break
 assert S['no compatible scaling'] and len(A)<len(P)
if __name__=='__main__':
 if len(argv)==1:run([p for p in primerange(601,30000) if p%24==1],600,5,31)
 else:run([int(l.split()[0]) for l in open('big.check')],5000,int(argv[1]),55)
