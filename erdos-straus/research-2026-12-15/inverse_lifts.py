"""Check both lifts and the exact normalized divisor criteria against direct searches."""
from collections import Counter
from math import gcd
from fractions import Fraction
from sympy import divisors,primerange,isprime
from progression import by_product
from dual import pairs
from mutual_inverse import minus_cf,neg

def data(p,u):
    a,b=-p%u,-pow(p,-1,u)%u
    c=(a*b-1)//u
    K,J=(p+a)//u,(p*b+1)//u
    assert a*b==1+c*u and 0<=c<min(a,b) and c==b*K-J
    return a,b,c,K,J

def check(p,q,A,B,C,D):
    assert min(q,A,B,C,D)>0 and A+B==q*C and 4*A*B*D==p*q+1
    assert neg(p,D)
    assert Fraction(4,p)==sum(Fraction(1,x) for x in (B*C*D,A*C*D,p*A*B*D))

def recover(p,u):
    a,b,c,K,J=data(p,u)
    if a%4!=3 or b%4!=3 or K*K*u%(4*c):return
    g=gcd(c,K)
    assert g==gcd(c,J) and u*g*g%(4*c)==0
    A,B,C,D=c//g,J//g,K//g,u*g*g//(4*c)
    check(p,b,A,B,C,D)
    assert gcd(A,B)==1 and 4*A*C*D==p+a
    return b,A,B,C,D

def scan(p):
    R={}; F=set()
    for u in range(4,2*p,4):
        a,b,c,K,J=data(p,u)
        assert c>0 and a%4==b%4==3
        for A in divisors(u//4):
            D=u//(4*A)
            if A>=K and (A+K)%a==0:
                F.add((a,K,A,(A+K)//a,D))
            if A<c:continue
            if (A-c)%b==0:i,j=(A-c)//b,0
            elif (A-c)%a==0:i,j=0,(A-c)//a
            else:continue
            q,B,C=b+j*u,J+j*p,K+i
            check(p,q,A,B,C,D)
            if A<=B:
                R[q,A,B,C,D]=(u,i,j)
    return F,R

if __name__=='__main__':
    for p,u in [(5233,2860),(97,68),(2222089,37),(121081,17)]:
        assert isprime(p)
        print(p,u,minus_cf(p,u),data(p,u),'F2',recover(p,u))
    seen=Counter(); examples={};nf=0
    for p in primerange(73,1100):
        if p%24!=1:continue
        F,R=scan(p)
        assert set(R)==by_product(p)
        assert F=={(q,A,B,C,D) for q in range(3,p,4)
                   for A,B,C,D in pairs(p,q,1) if A<=B}
        nf+=len(F)
        for row,(u,i,j) in sorted(R.items()):
            tag='lift a' if i else 'lift b' if j else 'least'
            seen[tag]+=1
            examples.setdefault(tag,(p,row,(u,i,j)))
    print('F1',nf,'F2',seen)
    assert len(seen)==3
    for k,v in examples.items():print(k,v)
