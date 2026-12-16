from energy import *
def fuse(q,p,H):
 V=Counter(H)
 for x,a in H.items():V[x*(p%q)%q]+=a
 return V
def odd(D,q):
 g=len(units(q));a=sum(D.values())
 return g*sum((D.get(x,0)-D.get(-x%q,0))**2 for x in units(q))<4*a*a
def certificates(p,q):
 flags=set()
 for j,W in enumerate(((p+q)//4,(p*q+1)//4)):
  V=Counter(int(x%q) for x in divisors(W))
  if j==0: V=fuse(q,p,V)
  hit=any(-x%q in V for x in V)
  if hit:flags.add('hit')
  for name,H in [('weighted',V),('support',dict.fromkeys(V,1))]:
   if odd(H,q):
    assert hit
    flags.add(name)
  T=weights(q,factorint(W),'binomial')
  if not j:T=fuse(q,p,T)
  if odd(T,q):
   assert hit
   flags.add('binary')
  if len(V)*2>len(units(q)):flags.add('count')
 return flags
if __name__=='__main__':
 C=Counter();rem=[]
 for l in open('big.check'):
  p,s=map(int,l.split()); firsts={}
  for q in range(3,100,4):
   cert=certificates(p,q)
   if q<=s:assert ('hit'in cert)==(q==s)
   for t in cert:firsts.setdefault(t,q)
   if len(firsts)==5:break
  for t in ['count','weighted','support','binary','hit']:C[t,firsts.get(t,999)]+=1
  if firsts.get('weighted',999)>55:rem.append((p,s,firsts))
 for t in ['count','weighted','support','binary','hit']:
  print(t,[(q,n) for (b,q),n in sorted(C.items()) if b==t],sum(n for (b,q),n in C.items() if b==t and q<=55))
 print(rem[:8])
