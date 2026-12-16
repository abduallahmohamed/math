"""Finite checks of local compatibility and ratio normalization in the density proof."""
from collections import Counter
from math import gcd,prod
from sympy import divisor_count,divisors,factorint,jacobi_symbol,primerange,totient
from denominator_gap import brute, unpack
from square_shift import components

def square_units(L):
    return {x*x%L for x in range(L) if gcd(x,L)==1}

def local():
    H=7;L=24*5*7;R=square_units(L)
    print('square units',L,len(R))
    for g in divisors(L):
        counts=Counter(x%g for x in R)
        assert set(counts)==square_units(g) and len(set(counts.values()))==1
        index=totient(g)//len(counts)
        assert index<=2**(len(factorint(g))+1)
    c=Counter()
    for n in range(3,75):
        for q in divisors(n):
            if q%4!=3:continue
            z=n//q
            for w in range(1,n):
                if gcd(w,z)>1 or gcd(w,q)>1:continue
                Q=n*n-w*w
                smooth=max(factorint(Q))<=H
                g=gcd(Q,L)
                for f,a in [(1,-q%Q),(2,-pow(q,-1,Q)%Q)]:
                    if a%g not in square_units(g):ok=False
                    else:ok=True
                    c[smooth,ok]+=1
                    if smooth:assert not ok
    print('smooth, compatible',sorted(c.items()))
    assert c[False,True] and c[True,False]

def ratios():
    cases=Counter()
    for p in primerange(73,601):
        if p%24!=1:continue
        for D in brute(p):
            f,q,t,m,s=unpack(p,D)
            d,z=components(t);w=s//(d*z)
            g=gcd(z,w);z//=g;w//=g;d*=g*g
            n=q*z
            assert 0<w<n and gcd(q,w)==1
            Q=n*n-w*w
            assert d*Q==(p+q if f==1 else p*q+1)
            assert t==d*z*z and s==d*z*w
            assert (s*n)==(m+(1 if f==1 else p))*w
            assert any(jacobi_symbol(int(r),p)==-1 for r in factorint(Q))
            if Q%2==0:assert Q%8==0 and q%8==7
            cases[f,g>1,Q%2==0]+=1
    print('family, common factor removed, Q even',sorted(cases.items()))
    assert sum(cases.values())==135 and any(b for a,b,e in cases)
if __name__=='__main__':local();ratios()
