from capacity import *
from collections import Counter
from math import comb,isqrt
def weights(q,F,mode):
 H={1:1}
 for r,e in F.items():
  K=Counter()
  for i in range(e+1):
   c=comb(e,i) if mode=='binomial' else 1
   for a,v in H.items():
    K[(a*pow(r,i,q))%q]+=c*v
  H=K
 return H
def threshold(H,q,w):
 g=len(units(q))
 a=sum(H.values())
 b=sum(t*t for t in H.values())
 f=sum((x*x+w)%q==0 for x in units(q))
 # measure ordinary -W, F6 has no fixed point because q=3 mod4
 G=g-f
 ordinary=2*len(H)>G
 CS=2*a*a>G*b
 # for unrestricted equal weights, integer partition min collision with S≤G/2
 m=G//2
 l,r=divmod(a,m)
 discrete=b<m*l*l+(2*l+1)*r
 # odd-character energy via direct ± differences
 odd=g*sum((t-H.get(-x%q,0))**2 if -x%q in H else 2*t*t for x,t in H.items())<4*a*a
 return ordinary,CS,discrete,odd
def first(p,stop=199):
 R={}
 for q in range(3,stop+1,4):
  for j,W in enumerate(((p+q)//4,(p*q+1)//4)):
   F=factorint(W)
   D=weights(q,F,'div')
   b=weights(q,F,'binomial')
   assert set(D)==set(b)
   ordinary,cs,discrete,odd=threshold(D,q,W)
   _,csb,db,ob=threshold(b,q,W)
   for mode,got in [('whole',ordinary),('cs',cs),('discrete',discrete),('odd',odd),('binomial',ob),('either',odd or ob)]:
    if got:R.setdefault(mode,(q,j,W,len(D)))
   if ordinary or cs or discrete or odd or ob:assert any(-x%q in D for x in D)
  if len(R)==6:break
 return R
if __name__=='__main__':
 S=Counter(); E=Counter();old=[];C=Counter()
 for line in open('big.check'):
  p,s=map(int,line.split());R=first(p)
  for k in ['whole','cs','discrete','odd','binomial','either']:
   q=R.get(k,(999,))[0]
   assert q>=s
   C[k,q]+=1
   if q==s:S[k,0]+=1
   for cap in (55,71,87,199):
    if q<=cap:S[k,cap]+=1
  if R['whole'][0]>55:old.append((p,{k:v[0] for k,v in R.items()}))
 for k in ['whole','cs','discrete','odd','binomial','either']:
  print(k,[(j,S[k,j]) for j in [0,55,71,87,199]],max(q for (m,q) in C if m==k))
 print(old)
