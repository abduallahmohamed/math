from capacity import *
from dual import triple
C=Counter()
for row in open('big.check'):
 p,s=map(int,row.split());found=set()
 for q in range(s,256,4):
  for W,forms in [((p+q)//4,[1,6]),((p*q+1)//4,[2])]:
   D={int(x%q) for x in divisors(W)}
   for f in forms:
    u=(-W if f==1 else -pow(4,-1,q))%q
    for H in subgroups(q):
     if len(H)==1:continue
     modes=set(['nontrivial'])
     if len(H)>2:modes.add('over2')
     if len(H)==len(units(q)):modes.add('whole')
     if not modes-found:continue
     info=cos(q,H,D,u)
     if info:
      a,b,c,d=next(pairs(p,q,f))
      triple(p,f,(a,d,q) if f==6 else (a,b,q))
      for mode in sorted(modes-found):
       C[mode,q]+=1
       if mode=='nontrivial' and s!=q:print('later',p,s,q,f,len(H),info)
      found|=modes
      break
  if len(found)==3:break
 for key in {'whole','over2','nontrivial'}-found:C[key,999]+=1
for mode in ['nontrivial','over2','whole']:
 print(mode,sorted((b,c) for (a,b),c in C.items() if a==mode))
