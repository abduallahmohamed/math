from dual import pairs, factorint, triple, Counter
from math import gcd
def factors(p,n):
 return {int(r):int(e) for r,e in factorint(n).items()}
def square(p,r):return pow(r,(p-1)//2,p)==1
def expand(S,r,q,lo,hi):
 return {a*pow(r,i,q)%q for i in range(lo,hi+1) for a in S}
def single(p,q,F,f,relax):
 # F1 and F2 target -1 with signed exponents. F6 uses d | N^2 and target -1/4.
 nr={r for r in F if not square(p,r)}
 T=-1%q if f!=6 else -pow(4,-1,q)%q
 out=set()
 for x in nr:
  S={1}
  for r,e in F.items():
   lo,hi=(-e,e) if f!=6 else (0,2*e)
   if r not in nr:
    S=expand(S,r,q,lo,hi)
   elif relax:
    S={a*pow(r,t,q)%q for t in range(lo,hi+1) if t%2==(x==r) for a in S}
   elif r==x:
    S=expand(S,r,q,-1,-1)|expand(S,r,q,1,1) if f!=6 else expand(S,r,q,1,1)
  if T in S:out.add(x)
 return out
def tests(p,q):
 N,M=(p+q)//4,(p*q+1)//4
 F={1:factors(p,N),2:factors(p,M)}
 F[6]=F[1]
 minimal=set();simple=set();full=set();sizes=set()
 for f in (1,2,6):
  for a,b,c,d in pairs(p,q,f):
   z=d if f==6 else a*b
   sig={r for r in F[f] if not square(p,r) and z%r==0}
   core={r for r in sig if factorint(z)[r]%2}
   assert len(core)%2==1
   sizes.add(len(core))
   if len(core)==1:full.add((f,next(iter(core))))
  exact={(f,r) for r in single(p,q,F[f],f,True)}
  assert exact=={x for x in full if x[0]==f},(p,q,f,full,exact)
  simple|={(f,r) for r in single(p,q,F[f],f,False)}
  for r in single(p,q,{t:e for t,e in F[f].items() if not square(p,t)},f,False):
   minimal.add((f,r))
 return minimal,simple,full,sizes
if __name__=='__main__':
 C=Counter();examples={}
 for line in open('big.check'):
  p,s=map(int,line.split());seen=set()
  for q in range(3,s,4):
   for w in [(p+q)//4,(p*q+1)//4]:
    seen|={r for r in factors(p,w) if not square(p,r)}
  m,a,b,z=tests(p,s)
  assert m<=a<=b and z
  key=(min(z),next((name for name,U in [('alone',m),('square helpers',a),('paired nonsquares',b)] if any(r not in seen for f,r in U)),'none'))
  C[key]+=1;examples.setdefault(key,(p,s,m,a,b,z))
 print(C)
 print(examples)
