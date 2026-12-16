"""Sharp lower bound for the part of t(H) outside N_2231. Run the C++ enumerator first."""
from math import prod
from least43retain import *
import subprocess
from sympy import factorint
from sympy.ntheory.modular import solve_congruence
from least43witness import small,hit
from least43profile import v as residue

def scan():
 counts=[0]*4
 good=[]
 for b in range(1,44):
    data=subprocess.check_output(['./least43retain',str(b)],text=True)
    rows={tuple(map(int,r.split())) for r in data.splitlines()}
    if b<=5:assert rows==set.union(*reuse(b))
    for v,g,k,f,Q in sorted(rows):
        t=b*v
        assert f*Q==4*t*t//g+1 and f==D+4*k*v and t%g==0
        counts[0]+=1
        if (a+f)%gcd(P,4*t):continue
        counts[1]+=1
        if any(e>1 for e in factorint(g).values()):continue
        counts[2]+=1
        R,m=map(int,solve_congruence((a,P),(-f,4*t)))
        assert (R+f)%(4*t)==m%(4*t)==m%P==0 and R%P==a
        w=gcd((R+D)//4,m//4)
        assert w%C==0 and gcd(w,D)==1
        r=residue*pow(w//C,-1,D)%D
        if any((4*h*pow(r,i,D)+1)%D==0 for h in divisors(w*w) for i in range(3)):continue
        counts[3]+=1
        good.append((b,v,g,k,f,Q,w//C,R,m))
 print('raw, congruent, squarefree, grouped miss',counts)
 print('survivors',good)
 assert counts==[14116,168,117,1]
 assert good==[(43,10750,215,12,518231,7671,5,124771732973101486290769,215*P)]
 assert (R0:=good[0][-2])==a+((R0-a)//P)*P
 assert (R0+D)//(4*C)%215==45 and gcd(P//(4*C),215)==1
 assert 5*C==10750*357 and (357*9+12)%43==0
 return good[0]

def equality(rule):
 b,v,g,k,f,Q,c,R,m=rule
 p=R+1973*m
 cert(p)
 assert p==387711765038222844855654769 and p%P==a and p%47==4
 n=(p+D)//4
 for q,w in [(D,n),(215,(p+215)//4),(167,(p+167)//4),(103,(103*p+1)//4)]:
    assert not hit(q,small(w))
    assert not any((4*h+1)%q==0 for h in divisors(w*w))
    print('miss',q,len(divisors(w*w)))
 N,M,H,e,_=info(p,f,Q)
 assert H==993837500 and e==0
 t=prod(int(r)**((i+1)//2) for r,i in factorint(H).items())
 assert t==v*b and gcd(t,n)==v and t*t==H*g
 start=f+8,Q+8
 assert step(p,start,2,1)==(f,Q)
 assert info(p,*start)[3]>0
 print('sharp',p,t,b,start,info(p,*start)[3],(f,Q),e,check(p,f,Q))
if __name__=='__main__':equality(scan())
