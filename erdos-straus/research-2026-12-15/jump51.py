"""A self-contained numerical certificate for a sharp shift change, and sieve controls."""
from linear51 import *
from dual import triple
from fractions import Fraction
from math import comb, factorial
from itertools import product

def prove_prime(p,y,a):
    # For every prime divisor v of p the order of a modulo v contains F.
    assert pow(a,p-1,p)==1
    F=1
    for j in primerange(2,y+1):
        if (p-1)%j:continue
        assert gcd(pow(a,(p-1)//j,p)-1,p)==1
        b=p-1
        while b%j==0:F*=j;b//=j
    assert F*F>p
    return F

def limited(p,q,side,y):
    W=(p*q+1)//4 if side==2 else (p+q)//4
    C=W
    for j in primerange(2,y+1):
        while C%j==0:C//=j
    H=W//C
    hit=cut(C,q,forbidden(q,H,goals(q,W,side)),1)
    if hit:check(p,q,side,W,*hit)
    return H,C,hit

def example():
    y=757;ell=761
    k,L=crt(y)
    assert list(primerange(y+1,ell+1))==[ell] and ell%3==2
    assert (-3-A*k-B)*pow(A*L,-1,ell)%ell==12
    k+=(12+119*ell)*L
    p,r=inputs(k)
    assert (p+3)%ell==0 and gcd(prod(primerange(2,y+1)),prod(forms(k)))==1
    F=prove_prime(p,y,73)
    print('prime',p)
    print('decimal length p, certified order factor',len(str(p)),len(str(F)))
    for q,f,W,H in rows(p):
        h,c,hit=limited(p,q,f,y)
        assert h==H and not hit
    assert limited(p,51,2,y)[:2]==(D,r)
    # Construct the hit using the cofactor whole. Both costs below leave r unsplit.
    x=23*73
    assert (x+151*r)%51==0
    triple(p,2,(x,151*r,51))
    assert budget(D*1171,51,{50})[0]==2 and r%51==1171%51
    print('first visible at',y,'q=51 F2, ratio',x,'over 151*r')
    assert limited(p,3,6,ell)[2]
    triple(p,1,(1,ell,3))
    print('first visible at',ell,'q=3 F1, ratio 1 over',ell)
    assert gcd(modulus(51,55),D*r)==1

def truncation():
    # Pointwise lower weights on finite blocks for all possible divisibility counts.
    for J in range(1,5):
        for h in (2,4):
            for ns in product(range(10),repeat=J):
                U=[sum((-1)**i*comb(n,i) for i in range(h+1)) for n in ns]
                L=prod(U)-sum(comb(n,h)*prod(U[:j]+U[j+1:]) for j,n in enumerate(ns))
                assert L<=int(not any(ns))
    # For h=80+2j the error divided by the local density is at most
    # exp(20)*19^h/h!. Consecutive such bounds have ratio below 1/16.
    assert Fraction(19**2,81*82)<Fraction(1,16)
    ratio=Fraction(3**20*19**80,factorial(80))*Fraction(16,15)
    assert ratio<Fraction(1,1000)
    print('upper bound on relative block loss in trillionths',1+int(ratio*10**12))
    assert 2*80+2*2==164
    # Verify that the root counts for all forms are distinct above the cutoff.
    a,L=crt(757)
    fs=forms(a)
    slopes=[x-y for x,y in zip(forms(a+L),fs)]
    for j in primerange(761,10000):
        roots={(-v*pow(s,-1,j))%j for s,v in zip(slopes,fs)}
        assert len(roots)==27
    print('distinct local roots for primes 761 through 10000 verified')
if __name__=='__main__':
    example()
    truncation()
