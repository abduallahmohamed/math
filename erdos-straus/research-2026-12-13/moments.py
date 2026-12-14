"""Exact finite controls for the signed product proof, standard library only."""
from itertools import product
from math import gcd,log,comb
from fractions import Fraction as F
def moments(q,h):
 units=[a for a in range(1,q) if gcd(a,q)==1]
 g=len(units)
 torsion=sum(x*x%q==1 for x in units)
 hits=total=total2=0
 for xs in product(units,repeat=h):
  D=[0]*q
  D[1]=1
  for x in xs:
   D=[D[i]+D[(i*x)%q]+D[i*pow(x,-1,q)%q] for i in range(q)]
  z=D[-1]
  hits+=z>0
  total+=z
  total2+=z*z
 size=g**h
 assert 0<hits<size
 mu=F(3**h-1,g)
 var=F(total2,size)-mu**2
 assert F(total,size)==mu and var<=2*mu+F(5**h*torsion,g*g)
 assert 1-F(hits,size)<=var/(mu**2)
 print('q, h, order, 2-torsion, misses, group tuples:',q,h,g,torsion,size-hits,size)
for q,h in [(3,5),(7,4),(11,4),(15,5),(27,3),(35,3),(51,3)]:moments(q,h)
# Equal supports and opposite sign on one coordinate. Supposing independence is false for q=15.
G=[a for a in range(1,15) if gcd(a,15)==1]
pairs=sum(x*y%15==14 and x*pow(y,-1,15)%15==14 for x,y in product(G,repeat=2))
assert pairs==4 and pairs!=1
for a,b,t,u in [(.5,.01,.47,.48),(.63,.0005,.574,.369)]:
 cost=t*log(t/u)-t+u
 print('alpha, margin over log group, rate, alpha minus rate:',a,t*log(3)-a,cost,a-cost)
 assert 1-a-b>u and t*log(3)>a
 if a==.63:assert cost<.049
# Check the truncated inversion error inequality on a finite grid.
for m in range(1,24):
 for n in range(m,80):
  assert 1+sum(2**j*comb(n,j) for j in range(m))<=3**m*comb(n,m)
print('controls passed')
