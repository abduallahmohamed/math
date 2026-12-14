from odd_check import *
from sympy import Poly, symbols, cyclotomic_poly
X=symbols('X')
@lru_cache(None)
def at_boundary(o,n,exps):
 # Test exact equality at a primitive o-th root using the cyclotomic polynomial.
 D=Poly(n,X)
 P=Poly(cyclotomic_poly(o,X),X)
 for i in exps:
  D=(D*Poly(2+X**i+X**((-i)%o),X)).rem(P)
 return (D-Poly(4**len(exps),X)).rem(P).is_zero
@lru_cache(None)
def phases(q):
 tabs=[];sizes=[]
 for r,e in factorint(q).items():
  m=r**e;g=primitive_root(m);d=(r-1)*(m//r)
  sizes.append(d);tabs.append({pow(g,i,m):i for i in range(d)})
 order=lcm(*sizes)
 logs={x:tuple(tab[x%(r**e)]*(order//n) for tab,n,(r,e) in zip(tabs,sizes,factorint(q).items())) for x in units(q)}
 chars=[{x:sum(i*j for i,j in zip(c,log))%order for x,log in logs.items()} for c in product(*(range(n) for n in sizes)) if sum(c)%2]
 assert len(chars)==len(units(q))//2
 return order,chars
def columns(p,q):
 N,M=(p+q)//4,(q*p+1)//4
 return [[int(r)%q for r,e in factorint(W).items() for _ in range(e)]+aux for W,aux in [(N,[p%q]),(M,[])]]
def evaluate(p,q):
 o,C=phases(q);B=columns(p,q)
 data=[]
 for l in B:
  scores=[prod((1+cos(2*pi*c[x]/o))/2 for x in l) for c in C]
  active={i for i,c in enumerate(C) if all(c[x]!=o//2 for x in l)}
  good=set()
  for i,s in enumerate(scores):
   if abs(s*len(C)-1)<1.e-8:
    assert at_boundary(o,len(C),tuple(sorted(C[i][x] for x in l)))
    good.add(i)
   elif s*len(C)>1:good.add(i)
  real={i for i,c in enumerate(C) if all(2*v%o==0 for v in c.values())}
  H=hist(q,[(1,x) for x in l])
  a,e,h=measure(q,H)
  assert abs(sum(scores)*2**(2*len(l))/len(C)-a)<1e-6
  if not h:assert good
  data.append((active,good,active&real,h,scores))
 return data
def grade_common(p,q):
 A,B=evaluate(p,q)
 if A[3] or B[3]:return 'hit'
 if A[2]&B[2]:return 'real'
 if A[1]&B[1]:return 'common'
 if A[0]&B[0]:return 'small'
 return 'disjoint'
if __name__=='__main__':
 for dataset in ['hard','controls']:
  from sympy import primerange
  D=Counter();E={};C=Counter()
  P=([tuple(map(int,l.split())) for l in open('big.check')] if dataset=='hard' else [(p,56) for p in primerange(73,50001) if p%24==1])
  for p,s in P:
   for q in range(3,s,4):
    k=grade_common(p,q)
    if dataset=='hard':assert k!='hit'
    D[k]+=1;C[k,q]+=1;E.setdefault(k,(p,q,columns(p,q)))
  print(dataset,D,E)
  for k in ['small','disjoint']:print(k,[(q,n) for (a,q),n in C.items() if a==k])
