"""Exact square-offset support and height controls at a bounded F6 modulus."""
from square_pair import reverse, dataset, gcd, isqrt, Counter, primerange
from offset import canonical
from families import entries,triple
from sympy import isprime,factorint
from collections import defaultdict
def generator_control():
 P=[p for p in primerange(601,30000) if p%24==1]
 alt=defaultdict(set)
 for m in range(4,601,4):
  E=defaultdict(list)
  for r,f,par in entries(m):
   if f==6:E[r].append(par)
  for p in P:
   for par in E[p%m]:
    triple(p,6,par)
    alt[p].add(par)
 assert dict(alt)=={p:set(L) for p,L in dataset(P,600).items()}
 print('independent family generator',len(alt),sum(map(len,alt.values())))
def main():
 P=[int(l.split()[0]) for l in open('big.check')]
 S=dataset(P,5000)
 Z=reverse(P,5000,9,10**30)
 counts=Counter();roots=[];blocked=[]
 for p,L in sorted(S.items()):
  choices=[]
  for B,D,q in L:
   a,c,d,t,e=canonical(p,B,D,q)
   # Independent admissibility criterion, stripping just one factor from D.
   good=[r for r in factorint(D) if pow(int(r),(p-1)//2,p)==p-1
         and all(pow(int(s),(p-1)//2,p)==1 for s in factorint(B*D//r))]
   assert bool(good)==(c==1 and isprime(d))
   if good:choices.append((isqrt(a),B,D,q))
  if not choices:
   assert p not in Z;blocked.append((p,L));continue
  roots.append(min(choices)[0])
  if p not in Z:counts['height']+=1
  elif not any(t<=55 for i,j,t,*_ in Z[p]):counts['t']+=1
  else:counts['covered']+=1
 print('with bounded F6',len(S),'prime residual possible',len(roots),'largest necessary numerator root with denominator one',max(roots))
 print('excluded witnesses',blocked)
 print('prime residual cases',sorted(counts.items()))
 for label,allow in [('1',lambda i,j:i==j==1),('numerator',lambda i,j:j==1),('either',lambda i,j:min(i,j)==1),('both',lambda i,j:True)]:
  V=[min(t for i,j,t,*_ in L if allow(i,j)) for L in Z.values() if any(allow(i,j) for i,j,*_ in L)]
  print(label,'full count, max minimum t, at t<=55',len(V),max(V),sum(t<=55 for t in V))
 assert len(S)==262 and len(roots)==258 and counts==Counter(covered=196,t=57,height=5)
if __name__=='__main__':generator_control();main()
