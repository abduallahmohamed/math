"""Check the first simultaneous witness, and all transfers at x=167,215,2231 and its dual 103."""
from math import gcd,prod
from sympy import divisors,factorint
from primecert43 import prove
from signed_arc43 import a,P,cert,check,info,step
from least43profile import C,f,J
z=696687603919515947923
V=16087**8*14717*z
p=4*C*V-f
U=(p+215)//6888
A=(p+167)//1032
B=(103*p+1)//(344*127)
def ds(L,q):
 S={1}
 for r in L:S={x*pow(r,i,q)%q for i in range(3) for x in S}
 return S
def hit(q,L):
 i=len(L)//2
 return bool({(-pow(4*x,-1,q))%q for x in ds(L[:i],q)} & ds(L[i:],q))
def small(n):
 F=[int(x) for x,e in factorint(n).items() for _ in range(e)]
 assert prod(F)==n
 for x in F:cert(x)
 return F
def signed(x,c,R,dual=False):
 # By construction the two factors of y/4 are coprime.
 assert x%4==3 and gcd(c,R)==1
 assert (p*x+1 if dual else p+x)==4*c*R
 m=p if dual else 1
 l=1 if dual else p
 return sorted(y for i in divisors(c) for j in [1,R] for y in [4*i*j,-4*i*j]
               if x+y>0 and (m*y+l)%x==0)
def verify():
 assert p%P==a and p%47==32
 for n in (p,z,U,A,B):prove(n)
 for n in (127,14717,16087):cert(n)
 assert z%f==1 and [r%f for r in (16087,14717)]==[470,1331]
 assert not {470,1331}&J
 for q,c,F,dual in [(215,1722,[U],False),(167,258,[A],False),(103,86,[127,B],True),
                   (f,C,[16087]*8+[14717,z],False)]:
    assert 4*c*prod(F)==(p*q+1 if dual else p+q)
    assert not hit(q,small(c)+F)
    print('miss',q,dual)
 assert not signed(167,258,A) and not signed(215,1722,U) and not signed(103,86*127,B,True)
 ys=sorted(y for h in divisors(C) for i in range(9) for b in [1,14717] for r in [1,z]
           for w in [4*h*16087**i*b*r] for y in [w,-w] if f+y>0 and (p+y)%f==0)
 assert len(ys)==4
 for y in ys:
    j=y//4
    d=(p+f)//y
    k=(d+1)//f
    assert (p+f+y)==4*f*j*k and d==f*k-1
    power=next(n for n in (2,3) if d in [(30 if n==3 else 714)*14717*16087**n*t for t in (1,z)])
    h=30 if power==3 else 714
    L=small(f)+small(C//h)+[16087]*(8-power)+([z] if j%z==0 else [])+small(k)
    assert prod(L)==(p+f+y)//4 and not hit(f+y,L)
    print('signed transfer miss',f+y,k)
 # positive and negative controls on the divisor test
 assert hit(7,[2,2,5]) and not hit(43,[5,19])
 for g in range(3,100,4):
    n=(p+g)//4
    for r in range(2,2000):
        if n*n%r==0 and (4*r+1)%g==0:
            q=(4*r+1)//g
            t=min(small(r))
            start=(g+4*t,q+4*t)
            assert step(p,start,t,1)==(g,q)
            check(p,g,q)
            print('independent ordinary exit',start,info(p,*start)[3],(g,q),r)
            return
if __name__=='__main__':verify()
