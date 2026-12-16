from fused import *
from itertools import combinations,product
from math import prod,lcm,cos,sin,pi
from sympy import primitive_root
from dual import triple
def blocks(q,W,p):
 F=factorint(W)
 B=[tuple(pow(r,i,q) for i in range(e+1)) for r,e in F.items()]
 if p:B.append((1,p%q))
 return B
def hist(q,B):
 H={1:1}
 for seq in B:
  U=Counter()
  for r in seq:
   for a,v in H.items():U[a*r%q]+=v
  H=U
 return H
def measure(q,H):
 e=sum(n*n for n in H.values())
 opp=sum(n*H.get(-a%q,0) for a,n in H.items())
 return e-opp,e,opp
def charsum(q,B):
 # Independent Fourier calculation using all characters of the odd prime power factors.
 tabs=[];sizes=[]
 for r,e in factorint(q).items():
  m=r**e;g=primitive_root(m);d=(r-1)*(m//r)
  sizes.append(d);tabs.append({pow(g,i,m):i for i in range(d)})
 order=lcm(*sizes)
 log={x:tuple(tab[x%(r**e)]*(order//n) for tab,n,(r,e) in zip(tabs,sizes,factorint(q).items())) for x in set(y for b in B for y in b)}
 roots=[complex(cos(2*pi*i/order),sin(2*pi*i/order)) for i in range(order)]
 total=0
 for coeff in product(*(range(n) for n in sizes)):
  if sum(coeff)%2==0:continue
  def chi(x):return roots[sum(i*j for i,j in zip(log[x],coeff))%order]
  total+=prod(abs(sum(chi(x) for x in b))**2 for b in B)
 return 2*total/prod(sizes)
def flags(q,B,numeric=False):
 H=hist(q,B);a,e,o=measure(q,H);n=sum(H.values());g=len(units(q))
 if numeric:assert abs(charsum(q,B)-a)<1e-6
 # Min energy when n items are divided as evenly as possible across g/2 bins
 t,r=divmod(n,g//2)
 lb=g//2*t*t+(2*t+1)*r
 basic=(a*g<2*n*n)
 improved=a<lb
 for i,b in enumerate(B):
  sub=hist(q,B[:i]+B[i+1:])
  lb=max(lb,len(b)*measure(q,sub)[1])
 if a<lb:assert o
 return basic,improved,a<lb,o>0
if __name__=='__main__':
 freq=Counter();ex=Counter();orig=Counter();cert=Counter();baseline=Counter()
 for row in open('big.check'):
  p,s=map(int,row.split());firsts={}
  for q in range(3,64,4):
   seen=False
   for j,W in enumerate(((p+q)//4,(p*q+1)//4)):
    B=blocks(q,W,0 if j else p)
    modes=flags(q,B,True)
    seen|=modes[3]
    for i,v in enumerate(modes):
     if v:firsts.setdefault(i,q)
    if modes[2]:
     f=next(f for f in ([2] if j else [1,6]) if list(pairs(p,q,f)))
     a,b,c,d=next(pairs(p,q,f))
     triple(p,f,(a,d,q) if f==6 else (a,b,q))
    if not modes[0] and modes[2] and p==4038617521 and q==51:
     print('exception',p,q,W,B,measure(q,hist(q,B)),[len(b)*measure(q,hist(q,B[:i]+B[i+1:]))[1] for i,b in enumerate(B)])
   if q<=s:assert seen==(q==s)
  for i in range(4):
   k=firsts.get(i,999)
   freq[i,k]+=1
   if k==s:orig[i]+=1
   if k<=55:cert[i]+=1
  if firsts.get(2,999)>55:print('not recovered',p,s)
 for i in range(4):print(['weighted','integer','collision','actual'][i],orig[i],cert[i],sorted((b,n) for (a,b),n in freq.items() if a==i))
 for q in range(3,56,4):
  for W in range(1,301):
   if gcd(W,q)>1:continue
   for p in [0,(4*W)%q]:
    B=blocks(q,W,p)
    m=flags(q,B,True)
    ds={int(r)%q for r in divisors(W)}
    exact=any(-d%q in ds or (p and (-d*p)%q in ds) for d in ds)
    assert exact==m[3] and (not any(m[:3]) or exact)
    baseline[m[2],exact]+=1
 print('controls',baseline)
