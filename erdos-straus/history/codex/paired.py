from research_paths import CLAUDE, SNAPSHOT
from frontier import *
from ast import literal_eval
def augmented(p,q):
 n=(p+q)//4
 for a in divisors(n):
  for b in divisors(n//a):
   if (a+p*b)%q==0:
    triple(p,6,(b,n//(a*b),q))
    return True
 return False
cases=[]
for row in open('frontier-3000000000.txt'):
 p,w=literal_eval(row)
 v=first(p,range(3,w[0]+1,4))
 z=next((q for q in range(3,v[0],4) if augmented(p,q)),v[0])
 cases.append((p,w[0],v[0],z))
for q in (31,43,47,51,55,59,67,71,103,107,131):
 print(q,[sum(c[i]>q for c in cases) for i in range(1,4)])
print('top augmented',sorted(cases,key=lambda a:-a[3])[:5])
print('F6 twist',[(a,b, triple(2017,6,(b,507//(a*b),11))) for a in divisors(507) for b in divisors(507//a) if (a+2017*b)%11==0][:1])
