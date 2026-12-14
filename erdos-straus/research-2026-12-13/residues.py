from frontier import *
from families import entries
from collections import Counter
def check(p,m,f,a):
 x,y,z=a
 assert p>m and p%24==1
 value={1:x*y,2:x*y,3:m,4:y*z,5:x*y*z,6:y,7:y}[f]
 assert pow(value,(p-1)//2,p)==p-1,(p,m,f,a,value)
def sweep():
 buckets={}
 for m in range(3,301):
  for r,f,a in entries(m):
   if f:buckets.setdefault((m,r),[]).append((f,a))
 count=Counter()
 for p in primerange(301,30001):
  if p%24!=1:continue
  for m in range(3,301):
   for f,a in buckets.get((m,p%m),[]):
    check(p,m,f,a)
    count[f]+=1
 assert set(count)==set(range(1,8))
 print(count,sum(count.values()))
if __name__=='__main__':sweep()
