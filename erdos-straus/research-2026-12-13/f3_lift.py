"""Search the F3 congruence at profiles (u,v), with p=1 away from 11 and 13."""
from math import gcd
from sympy import divisors
from sys import argv
from time import perf_counter

def component(m,r):
 d=1
 while m%r==0:m//=r;d*=r
 return d
def residue(m,u,v):
 a,b=component(m,11),component(m,13)
 return (1+(u-1)*(m//a)*pow(m//a,-1,a)+(v-1)*(m//b)*pow(m//b,-1,b))%m
def powers(r,K):
 a=1
 while a<=K:yield a;a*=r
def lift(K,u,v):
 assert gcd(u*(u+1),11)==gcd(v*(v+1),13)==1
 out=set();n=0
 for a in powers(11,K):
  for b in powers(13,K//a):
   R=a*b
   if R==1:continue
   r=residue(R,u,v)
   for direction in (0,1):
    h=r if not direction else pow(r,-1,R)
    start=4*((-h*pow(4,-1,R))%R)
    for t in range(start,min(R*R,K),4*R):
     n+=1
     for z in divisors(t+1):
      z=int(z)
      if z>=R:break
      s=(t+1)//z
      m=R*s
      if m>K or m%4!=3 or gcd(s,143)>1 or (R+z)**2%(4*t):continue
      x=t//gcd(t,R+z)
      D=t//(4*x*x)
      y=x*(m+1)//t
      B,C=(x,y) if not direction else (y,x)
      assert 4*B*C*D-1==m and (B+residue(m,u,v)*C)%m==0
      out.add(m)
 return sorted(out),n
def direct(K,u,v):
 out=set()
 for B in range(1,(K+1)//4+1):
  for C in range(1,(K+1)//(4*B)+1):
   for m in range(4*B*C-1,K+1,4*B*C):
    if (B+residue(m,u,v)*C)%m==0:out.add(m)
 return sorted(out)
if __name__=='__main__':
 if len(argv)>1:
  K=int(argv[1])
  a,n=lift(K,2,15);print('bound',K,'t candidates',n,'F3 moduli',a,flush=True)
 else:
  for u,v in ((2,1),(2,2),(2,15),(6,9),(6,22),(3,4),(8,5),(7,6)):
   A,n=lift(12003,u,v)
   assert A==direct(12003,u,v),(u,v,A)
   print('control',u,v,n,A)
  assert lift(1000,2,1)[0]==[143]
