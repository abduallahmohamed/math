"""One divisor class at fixed t, with direct denominator controls."""
from collections import Counter
from math import gcd,prod
from sympy import divisors,primerange,jacobi_symbol,isprime,factorint
from denominator_gap import brute,unpack
from square_shift import components

def candidates(p,f,t):
    d,z=components(t)
    x,y=(1,p) if f==1 else (p,1)
    if f==2 and t%p==0:return
    R=x*x+4*y*t;L=4*d*z
    for u in divisors(R):
        if u*u>R:break
        if (u+x)%L:continue
        v=R//u
        assert (v+x)%L==0
        a,b=(u+x)//L,(v+x)//L
        q,j=divmod(u+v+2*x,4*t)
        assert j==0 and a+b==q*z and 4*a*b*d==q*x+y
        assert q%4==3 and a<b
        X,Y,Z=a*d*z,b*d*z,a*b*d
        D=tuple(sorted((Z,p*X,p*Y) if f==1 else (p*Z,X,Y)))
        A,B,C=D
        assert 4*A*B*C==p*(A*B+B*C+C*A)
        if f==2:assert jacobi_symbol(d,p)==-1
        yield D,u,v,q

def fixed_d(p,d):
    # d squarefree in the gap normalization. Exhaust a≤b, then factor 4da²+1.
    for a in range(1,p//(2*d)+1):
        for q in divisors(4*d*a*a+1):
            if q%4!=3:continue
            b,j=divmod(p*q+1,4*d*a)
            if j or b<=a:continue
            z,j=divmod(a+b,q)
            if not j:yield q,z,b-a

def controls():
    yes=no=0
    for p in primerange(73,620):
        if p%24!=1:continue
        D=list(brute(p))
        for f in (1,2):
            data={d:unpack(p,d)[2] for d in D if unpack(p,d)[0]==f}
            for t in set(range(1,101))|set(data.values()):
                A={R for R,u,v,q in candidates(p,f,t)}
                assert A=={r for r in data if data[r]==t}
                if A:yes+=1
                else:no+=1
    print('fixed t comparisons, nonempty, empty',yes,no)
    for p in (577,601,1201,2521):
        nu=next(r for r in primerange(2,p) if jacobi_symbol(r,p)==-1)
        R=set(fixed_d(p,nu))
        L={components(unpack(p,d)[2])[0] for d in brute(p) if unpack(p,d)[0]==2}
        assert bool(R)==(nu in L)
        print('p, least nonsquare, solutions at d=nu, all d',p,nu,sorted(R),sorted(L))
    assert not list(fixed_d(601,7))
    assert list(fixed_d(1201,11))==[(159,1,89)]
    assert list(fixed_d(2521,11))==[(27,4,74)]
    for p,d,q,w,m,U,V in [(313,14,39,8,23,6,29),(25801,14,15,16,239,268,251)]:
        assert isprime(p) and q*m-d*w*w==1 and d*q*U*U-m*V*V==p
        assert gcd(U,V)==1 and jacobi_symbol(d,p)==-1
        assert not list(fixed_d(p,d))
        print('primitive form without d-witness',p,d,'congruence remainder',(p+m)%(d*q))
    Ts=[1,2,3,4,6,9,12,18,36]
    for p in (97,313,3361):
        print('exponent-two hits',p,[(t,f) for t in Ts for f in (1,2) if list(candidates(p,f,t))])
    assert not any(list(candidates(3361,f,t)) for t in Ts for f in (1,2))
    for p,t in [(313,16),(457,5)]:
        d,z=components(t);L=4*d*z
        r=1+4*p*t
        S={v%L for v in divisors(r)};G={1}
        for _ in range(L):G|={a*b%L for a in G for b in S}
        assert L-1 in G-S
        print('subgroup near miss',p,t,L,sorted(S))
if __name__=='__main__':controls()
