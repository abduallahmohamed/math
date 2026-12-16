"""Reusing the factors of a missed shift at a different first label."""
from math import gcd,isqrt
from sympy import divisors
from least43profile import X,C,f as D
from signed_arc43 import a,P,check,cert,info,step

def reuse(b):
 # t=t(H)=bv, v=gcd(t,N_D), H=t²/g and f=D+4kv
 neg=set()
 pos=set()
 for v in range(1,(D-1)//4+1):
    t=b*v
    for g in divisors(t):
        u=4*t*t//g+1
        for f in range(D-4*v,0,-4*v):
            if u%f==0 and gcd((D-f)//(4*v),b)==1:
                neg.add((v,g,(f-D)//(4*v),f,u//f))
 # u=(DQ-1)/(4v)>0. From fQ=4t²/g+1 get b²v=g(u+kQ).
 # Thus (b²D-4gku)v=g(Du+k), giving a finite three-variable search.
 cap=(D*b*b-1)//4
 for g in range(1,cap+1):
    for k in range(1,cap//g+1):
        if gcd(k,b)!=1:continue
        for u in range(1,cap//(g*k)+1):
            v,r=divmod(g*(D*u+k),D*b*b-4*g*k*u)
            if r or v==0 or b*v%g:continue
            Q,r=divmod(4*v*u+1,D)
            if r or Q%4!=3:continue
            f=D+4*k*v
            assert f*Q==4*(b*v)**2//g+1
            pos.add((v,g,k,f,Q))
 return neg,pos

def possible(row,b):
 v,g,k,f,Q=row
 if (a+D)%(4*gcd(P//4,v)):return False
 if (a+f)%(4*gcd(P//4,b*v)):return False
 return all(r%D in X for r in divisors(v//gcd(v,C)))
def sharp():
 p,d,S=337,43,19
 cert(p)
 assert p%24==1 and ((p+d)//4)==S*5
 assert not any((4*h+1)%d==0 for h in divisors((S*5)**2))
 T,Q,A=5,23,13
 assert d*Q==4*S*A+1 and Q+A==(T+1)**2
 f=d+4*S
 _,M,H,e,_=info(p,f,Q)
 assert H==S*36 and M*M==H*S*289 and e==0
 assert step(p,(f+8,Q+8),2,1)==(f,Q)
 print('equality',p,d,S,T,A,Q,f,check(p,f,Q))
if __name__=='__main__':
 sharp()
 for b in range(1,6):
    N,R=reuse(b)
    if b==1:assert len(R)==19 and (7683,13,1,32963,(4*7683**2//13+1)//32963) in R
    good=sorted(row for row in N|R if possible(row,b))
    print(b,len(N),len(R),len(good),good[:4])
    if good:break
