"""Exact horizon for using recurring prime powers and one unsplit remainder."""
from dual import pairs, triple, divisors, factorint, primerange, Counter
from math import gcd, lcm
from functools import lru_cache
from sympy import isprime
def shifts(K):
 return range(3,K+1,4)
def values(p,q):
 return ((p+q)//4,(p*q+1)//4)
@lru_cache(None)
def modulus(q,K):
 return lcm(*[abs(q-s)//4 for s in shifts(K) if s!=q],
            *[(q*s-1)//4 for s in shifts(K)])
def shared(W,q,K):
 return gcd(W,modulus(q,K))
@lru_cache(None)
def first_recurrence(q,m):
 # horizon includes the original q. m is a prime power coprime to q
 assert gcd(q,m)==1 and m>1
 if q-4*m>=3:return q
 return max(q,min(q+4*m,pow(q,-1,4*m)))
@lru_cache(None)
def need(q,n):
 return max([q]+[first_recurrence(q,int(r**e)) for r,e in factorint(n).items()])
def cost(q,a,b,d):
 return min(need(q,a*b),need(q,b*d),need(q,a*d))
def actual(p,q):
 best=[None,None]
 for f in (1,2,6):
  for a,b,c,d in pairs(p,q,f):
   if f==6:a,b=c,a
   cand=(need(q,a*b),cost(q,a,b,d))
   for i,x in enumerate(cand):
    best[i]=x if best[i] is None else min(x,best[i])
 return best
@lru_cache(None)
def split(H):
 return [(int(x),int(y),H//(x*y)) for x in divisors(H) for y in divisors(H//x)]
def test(p,q,K,check=False):
 result=[False,False]
 for j,W in enumerate(values(p,q)):
  H=shared(W,q,K);C=W//H
  if check:
   L=lcm(*(gcd(W,V) for s in shifts(K) for i,V in enumerate(values(p,s)) if (s,i)!=(q,j)))
   assert L==H and need(q,H)<=K
   for r,e in factorint(W).items():
    assert all((H%r**t==0)==(first_recurrence(q,int(r**t))<=K) for t in range(1,e+1))
  for x,y,z in split(H):
   for k,(a,b,d) in enumerate(((x,y,z*C),(C*x,y,z),(x,C*y,z))):
    f=(j+1 if (a+b)%q==0 else 6 if j==0 and (a+p*b)%q==0 else None)
    if f:
     triple(p,f,(b,d,q) if f==6 else (a,b,q))
     result[1]=True
     if k==0:result[0]=True
     if result[0]:return result
 return result
def smoke():
 for p,q in [(73,3),(73,7),(27420121,11),(285673441,47)]:
  print('smoke',p,q,test(p,q,55,True),actual(p,q))
 assert test(27420121,11,55)==[False,False]
 assert test(285673441,47,55)[1]
def controls():
 stats=Counter()
 for p in primerange(73,50001):
  if p%24!=1:continue
  for q in shifts(55):
   A=actual(p,q)
   T=test(p,q,55,True)
   assert T==[v is not None and v<=55 for v in A]
   stats[('shared' if T[0] else 'bundle' if T[1] else 'split' if A[1] else 'miss')]+=1
 print('controls by (p,q)',stats)
def hard():
 cases=[tuple(map(int,s.split())) for s in open('big.check')]
 stats=Counter();extra=Counter();records=[];examples={}
 for p,s in cases:
  assert isprime(p)
  A=actual(p,s)
  assert A[1] and A[1]<=A[0]
  for K in {s,55,A[1],A[0],max(s,A[1]-4)}:
   if K<=511:assert test(p,s,K,True)==[k<=K for k in A]
  tag='shared' if A[0]<=55 else 'bundle' if A[1]<=55 else 'split'
  stats[tag]+=1
  examples.setdefault(tag,(p,s,A))
  t=[next((q for q in shifts(55) if test(p,q,55)[i]),None) for i in (0,1)]
  assert all(q is None or q>=s for q in t)
  extra['shared' if t[0] else 'bundle' if t[1] else 'split']+=1
  records.append((A[1],p,s,A[0]))
 print('first hit at K=55',stats,examples)
 print('any q through 55',extra)
 print('first hit horizon (bundle, p, q, shared only) top 4',sorted(records)[-4:])
 print('horizon at most K, using original first hit only',[(K,sum(k<=K for k,p,s,u in records),sum(u<=K for k,p,s,u in records)) for K in (55,127,255,511,1023,4095,65535)])
 for p in (403161529,61058530129,80847856489,88340021641):
  q=35
  print('conflict q=35',p,[(shared(W,q,55),[(int(r),r%q,first_recurrence(q,int(r))) for r in sorted(factorint(W)) if r%q in (29,6,8,22,13,27)]) for W in values(p,q)])
@lru_cache(None)
def squares(H):
 return tuple(int(x) for x in divisors(H*H))
def independent(p,q,K,bundle):
 for j,W in enumerate(values(p,q)):
  H=lcm(*(gcd(W,V) for s in shifts(K) for i,V in enumerate(values(p,s)) if (s,i)!=(q,j)))
  C=W//H
  targets={-H%q} if j else {-H%q,(-p*H)%q}
  for m in ((1,C%q,pow(C,-1,q)) if bundle else (1,)):
   if any(d*m%q in targets for d in squares(H)):return True
 return False
def adaptive():
 cases=[tuple(map(int,s.split())) for s in open('big.check')]
 for i in (0,1):
  remaining=cases
  for K in range(35,512,4):
   survivors=[];hits=[]
   for p,s in remaining:
    q=next((q for q in shifts(K) if test(p,q,K)[i]),None)
    assert q==next((t for t in shifts(K) if independent(p,t,K,i)),None)
    if q is None:survivors.append((p,s))
    else:
     assert q>=s and test(p,q,K,True)[i]
     assert actual(p,q)[i]==K
     hits.append((p,q))
   if K in (55,79,95,127,139,143,163) or not survivors:
    print('allow remainder in ratio',bool(i),'K',K,'remaining',len(survivors),*(() if survivors else ('last',hits)))
   if not survivors:break
   remaining=survivors
  assert not survivors
 p,q=11111390761,59
 N=values(p,q)[0]
 assert shared(N,q,139)==45 and shared(N,q,143)==1665
 assert (q*143-1)//4==37*57 and (15+p*37)%q==0
 print('last bundled example',triple(p,6,(37,N//(15*37),q)))
def prove_prime(p,L):
 # L | p-1. Force each prime divisor to be 1 mod L.
 assert (p-1)%L==0 and L*L>p
 for r in factorint(L):
  assert r<=1000 and all(r%d for d in range(2,r))
  assert any(pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//r,p)-1,p)==1 for a in range(2,500))
def obstruction():
 for K in (7,11,15,23,35,55):
  L=lcm(24,*(4*q*modulus(q,K) for q in shifts(K)))
  p=next(1+t*L for t in range(1,10000) if isprime(1+t*L))
  prove_prime(p,L)
  assert all(not any(test(p,q,K,K<=15)) for q in shifts(K))
  print('p=1 mod period, K',K,'digits',len(str(p)),'p',p)
if __name__=='__main__':
 smoke();hard();controls();adaptive();obstruction()
