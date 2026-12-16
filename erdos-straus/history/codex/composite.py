from research_paths import CLAUDE, SNAPSHOT
from frontier import *
from ast import literal_eval
P=[literal_eval(s) for s in open('frontier-3000000000.txt')]
R=[]
for p,w in P:
 v=first(p,range(3,w[0]+1,4))
 assert v and v[0]<=w[0]
 assert all(not direct(p,q,f) for q in range(3,v[0],4) for f in (1,2))
 assert direct(p,v[0],v[1])
 R.append((v[0],p,w,v))
print('highest mixed',sorted(R,reverse=True)[:8])
print('prime >107',[x for x in R if x[2][0]>107])
for q in [31,43,59,71,83,103,107,127,131]:
 print(q,sum(w[0]>q for _,w in P),sum(y>q for y,*_ in R))
p=2298978049
print(factorint((p+1)//2),factorint(p+4),triple(p,2,(1,74,15)),triple(p,3,(6,1,4)))
