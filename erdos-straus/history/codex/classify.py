from research_paths import CLAUDE, SNAPSHOT
from frontier import *
def predict(p,q,f):
 n=(p+q if f==1 else p*q+1)//4
 if q==15:
  assert p%5 in (1,4)
  return all(r%15 in (1,2,4,8) for r in factorint(n))
 excluded={11:{2,6},23:{5,14}}[q]
 L=[int(r%q) for r,b in factorint(n//((q+1)//4)).items() for _ in range(b) if r%q!=1]
 return (all(pow(r,(q-1)//2,q)==1 for r in L) or
         (len(L)<=2 and set(L)<=excluded and (f==2 or len(set(L))==len(L))))
def check(p,q,f):
 n=(p+q if f==1 else q*p+1)//4
 for a in divisors(n):
  for b in divisors(n//a):
   if (a+b)%q==0:
    triple(p,f,(a,b,q))
    return True
   if f==1 and (a+p*b)%q==0:
    assert (4*b*b*(n//(a*b))+1)%q==0
    triple(p,6,(b,n//(a*b),q))
    return True
 return False
if __name__=='__main__':
 for q in (11,15,23):
  for f in (1,2):
   cases=missing=0
   for p in primerange(25,200001):
    if p%24!=1 or (q==15 and p%5 not in (1,4)):continue
    cases+=1
    hit=check(p,q,f)
    assert predict(p,q,f)==(not hit),(p,q,f)
    missing+=not hit
   print(q,f,cases,missing)
 for p in [2017,2298978049,2927257369]:
  print(p,[(q,f,check(p,q,f)) for q in (11,15,23) for f in (1,2)])
