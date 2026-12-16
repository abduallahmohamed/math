"""Direct divisor-first experiment. Compare the generated witnesses to an independent F6 list."""
from offset import *
from sympy import jacobi_symbol
from math import lcm

def forward(P,M,J,T):
 out=defaultdict(set);stats=Counter()
 for R in primerange(5,M//4+1):
  tab=defaultdict(list)
  for p in P:
   if pow(p,(R-1)//2,R)==R-1:tab[p%R].append(p)
  if not tab:continue
  for j in range(1,J+1,2):
   a=j*j
   for t in range((-a*R)%4,T+1,4):
    if gcd(t,a*R)!=1:continue
    H=(a*R+t)//4
    stats['targets']+=1
    for e in divisors(H*H):
     stats['divisors']+=1
     if (e+a*H)%t:continue
     r=(-e*pow(H,-1,R))%R
     for p in tab.get(r,()):
      stats['before offset check']+=1
      V=invert(p,a,1,R,t,e)
      if not V:stats['no compatible scaling']+=1
      elif all(4*B*D>M for B,D,q in V):stats['over bound']+=1
      for B,D,q in V:
       if 4*B*D<=M:out[p].add((j,t,e,B,D,q))
 return out,stats

def reverse(P,M,J,T):
 ans=defaultdict(set)
 for p,L in dataset(P,M).items():
  for B,D,q in L:
   for j in range(1,J+1,2):
    a=j*j
    if gcd(q,a)!=1:continue
    c=split(B,p-a);d=split(D,p-a)
    if c!=1 or d<5 or not all(d%i for i in range(2,isqrt(d)+1)):continue
    h=B*D//d
    if (p-a)%(4*h):continue
    # Use the closed formula for t and retrieve e from the two shifts.
    w=(4*B*B*D+1)//q
    t,r=divmod(q+a*a*w+2*a,4*B*h)
    assert not r
    if t>T:continue
    z=(q+a)//(4*h);k=(a*w+1)//(4*h)
    e=(a*d+t)*z//(4*k)
    ans[p].add((j,t,e,B,D,q))
 return ans

def run(P,M,J,T):
 A,S=forward(P,M,J,T)
 B=reverse(P,M,J,T)
 assert dict(A)==dict(B)
 print('N M J T',len(P),M,J,T,S)
 print('matched primes',len(A),'witness tuples',sum(map(len,A.values())))
 for u in (1,7,T):
  print('t <=',u,[(j,sum(any(x<=j and y<=u for x,y,*_ in L) for L in A.values())) for j in range(1,J+1,2)])
 for p,L in sorted(A.items()):
  if min(L)[0]>1:
   j,t,e,b,d,q=min(L)
   print('gain',p,min(L),triple(p,6,(b,d,q)));break
 assert S['no compatible scaling'] and len(A)<len(P)
if __name__=='__main__':
 run([p for p in primerange(601,30000) if p%24==1],600,5,31)
 run([int(l.split()[0]) for l in open('big.check')],5000,9,55)
