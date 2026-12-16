"""Rational controls for the weighted small-divisor bound and the gap-count proof."""
from fractions import Fraction as F
from math import prod,isqrt
from sympy import divisors,divisor_count,factorint

def weight(n):
    return prod(F(3,2) if e==1 else 100*(e+1) for e in factorint(n).values())

def sqrt_up(x):
    return F(1+isqrt(int(x*10**24)),10**12)

def moments():
    assert sqrt_up(F(16,27))+F(2,9)<1
    assert sqrt_up(F(3,8))+sqrt_up(F(2,27))+F(1,10)<1
    for m in range(2,201):
        P=[F(2*(m-e),m*(m+1)) for e in range(m)]
        total=sum(sqrt_up(m*v**3/(1 if e==0 else F(3,2) if e==1 else 100*(e+1))) for e,v in enumerate(P))
        assert total<1
        if m>=3:assert m*P[1]**3<=F(1,9)
    for n in range(1,1001):
        assert divisor_count(n)<=27*sum(weight(g) for g in divisors(n) if g**3<=n)
    print('local moments 2..200, weighted divisor bounds 1..1000 verified')
    for e in range(1,12):
        res={}
        for x in range(1,2**e,2):
            j=x*x%(2**e);res[j]=res.get(j,0)+1
        assert max(res.values())==min(2**(e-1),4)
    print('odd unit square fibers verified through 2^11')
if __name__=='__main__':moments()
