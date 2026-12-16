from research_paths import CLAUDE, SNAPSHOT
from dual import *
def obstructions(n,q,targets):
 # Reachable sets with capped and unrestricted exponents
 S={1};G={1}
 for r,e in factorint(n).items():
  u=int(r)%q
  for _ in range(e):
   S={s*t%q for t in (1,u,pow(u,-1,q)) for s in S}
  H={1};t=u
  while t not in H:
   H.add(t)
   t=t*u%q
  G={s*t%q for s in G for t in H}
 assert S<=G
 return len(S),len(G),bool(targets&S),bool(targets&G)
counts=Counter(); first=Counter(); examples={}
for line in open(SNAPSHOT / 'big.check'):
 p,q=map(int,line.split())
 steps=[]
 for k in range(3,q+1,4):
  N,M=(p+k)//4,(p*k+1)//4
  x=obstructions(N,k,{k-1,-p%k})
  y=obstructions(M,k,{k-1})
  assert (x[2] or y[2])==(q==k)
  hasnr=any(pow(int(r),(p-1)//2,p)==p-1 for r in factorint(N*M))
  typ='hit' if k==q else 'multiplicity' if x[3] or y[3] else 'subgroup' if hasnr else 'quadratic'
  counts[typ]+=1
  examples.setdefault(typ,(p,k,N,M,x,y))
  steps.append(typ)
 first['multiplicity' if 'multiplicity' in steps else 'subgroup' if 'subgroup' in steps else 'quadratic']+=1
print('by attempt',counts,'by prime',first)
print(examples)
