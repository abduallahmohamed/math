from root_case import *
@lru_cache(None)
def units(q):
 return frozenset(i for i in range(q) if gcd(i,q)==1)
@lru_cache(None)
def subgroups(q):
 G=units(q)
 waiting=[frozenset({1})];seen=set(waiting)
 for A in waiting:
  for u in G-A:
   B=frozenset(generated(q,[*A,u]))
   if B not in seen:seen.add(B);waiting.append(B)
 return sorted(seen,key=lambda h:(-len(h),sorted(h)))
def cos(q,H,D,u):
 seen=set()
 for a in sorted(D):
  if a in seen:continue
  A={a*x%q for x in H}
  seen.update(A)
  B={u*pow(a,-1,q)*x%q for x in H}
  if A==B:
   f=sum(x*x%q==u for x in A)
   if 2*len(A&D)>len(H)-f:
    return len(H),a,len(A&D),len(A&D),f
  elif len(A&D)+len(B&D)>len(H):
   return len(H),a,len(A&D),len(B&D),0
def grade(p,q):
 out=[]
 for W,forms in [((p+q)//4,[1,6]),((p*q+1)//4,[2])]:
  D={int(x)%q for x in divisors(W)}
  for f in forms:
   u=(-W if f==1 else -pow(4,-1,q))%q
   B=next((v for H in subgroups(q) if (v:=cos(q,H,D,u))),None)
   assert bool(B)==bool(list(pairs(p,q,f)))
   if B:out.append((B[0],len(units(q)),f,W,u,B,len(D)))
 return out
if __name__=='__main__':
 C=Counter();D=Counter();ex={}
 for l in open('big.check'):
  p,q=map(int,l.split()); old=max(tests(p,q))[0]
  hit=max(grade(p,q));h,g=hit[:2]
  k='whole' if h==g else 'half' if 2*h==g else 'larger' if h>2 else 'pair' if h==2 else 'single'
  C[k]+=1
  if old<3:D[k]+=1;ex.setdefault(k,(p,q,hit))
 print(C,D,ex)
