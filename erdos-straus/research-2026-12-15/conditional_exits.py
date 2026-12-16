"""Finite positive and negative controls for the conditional count proof."""
from fractions import Fraction as F
from math import prod,gcd
from sympy import isprime
from sympy.ntheory.modular import crt
from closure_check import cert,witness
from mutual_inverse import inverse_data,neg

# (m,d) at fixed q. These small examples test the algebra, not the asymptotic cutoffs.
rows={19:[(1,7)],47:[(1,7)],101:[(1,15)],89:[(1,7),(2,23)]}

def active(r,q):
    return [(m,d) for m,d in rows[q] if (r+d)%(4*m)==0]

def realized(r,q):
    return [(m,d) for m,d in active(r,q) if (r+d)%q==0]

def check_moments():
    primes=(19,89)
    period=8*prod(primes)
    order=4
    central=F(0)
    exact=F(0)
    for b in range(8):
        x,y=(F(len(active(b,q)),q) for q in primes)
        mu=x+y
        pmf=((1-x)*(1-y),x*(1-y)+(1-x)*y,x*y)
        counts=[0]*3
        for r in range(b,period,8):
            counts[sum(len(realized(r,q)) for q in primes)]+=1
        assert [F(c,prod(primes)) for c in counts]==list(pmf)
        central+=sum(z*(i-mu)**order for i,z in enumerate(pmf))/8
        exact+=sum(z*(i-mu)**order for i,z in enumerate(counts))/period
    assert central==exact and central>0
    assert len(active(1,89))==2 and len(active(5,89))==1 and not active(2,89)
    # Compare one shifted incomplete interval against a full period.
    X,offset=10003,10**15+17
    def score(r):
        return (sum(len(realized(r,q))-F(len(active(r,q)),q) for q in primes))**order
    diff=abs(sum(score(r) for r in range(offset,offset+X))/X-exact)
    assert 0<diff<=F(6**order,X)
    print('period, fourth centered moment, shifted discrepancy',period,exact,diff)

def controls():
    for q,choices in rows.items():
        assert isprime(q)
        for m,d in choices:
            h,e=divmod(4*m*q+1,d)
            assert not e and max(d,h)<q and d%4==h%4==3 and gcd(m,d)==1
    marks=[7,7,15,23]
    x,M=map(int,crt([24,*rows],[1,*[-d for d in marks]]))
    p=next(t for t in range(x,x+1000*M,M) if isprime(t))
    cert(p)
    used=set()
    print('constructed simultaneous-hit prime',p)
    for q,d in zip(rows,marks):
        (m,delta),=realized(p,q)
        assert d==delta
        U=4*m*q
        h=(U+1)//d
        v=(p+d)//U
        assert neg(p,U) and inverse_data(p,U)==(d,h,1,v,h*v-1)
        row,den=witness(p,1,v,d,2)
        assert row==(2,1,h*v-1,v,m*q,h)
        if q!=47:
            assert not used.intersection(den)
            used.update(den)
        print('q,m,d,h,U,denominators',q,m,d,h,U,den)
    assert len(used)==9 and (4*47+1)//7==(4*101+1)//15
    assert not realized(p+24,19)

if __name__=='__main__':
    check_moments()
    controls()
