from least43joint import F
from sympy import factorint,isprime,sqrt_mod
from math import isqrt
js={3:0,4:1728,7:-3375,8:8000,11:-32768,19:-884736,43:-884736000,67:-147197952000,163:-262537412640768000}
def candidates(n):
 for d,j in js.items():
  for r in sqrt_mod(-d,n,all_roots=True):
   for u in range(r,4*n,n):
    if (u*u+d)%(4*n):continue
    a,b=4*n,u
    while b*b>4*n:a,b=b,a%b
    if not b:continue
    s,v=divmod(4*n-b*b,d)
    if v or isqrt(s)**2!=s:continue
    ks=[b]
    if d==3:ks.extend([(b+3*isqrt(s))//2,abs(b-3*isqrt(s))//2])
    if d==4:ks.append(2*isqrt(s))
    for k in ks:
     yield (n+1+k,d)
     yield (n+1-k,d)
    break
def tests(n):
 for m,d in dict([(n-1,-1),(n+1,1)]+list(candidates(n))).items():
  parts=factorint(m,limit=1000)
  q=int(max(parts))
  if isprime(q) and q*q>9*n and q<n:print(n,d,m,q,flush=True)
if __name__=='__main__':
 for j,(x,y) in enumerate(F):
  if j>=2:tests((x+2332179*y)//(127 if j==4 else 1))
