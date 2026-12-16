"""Tests for label choices after the order-four example. No estimate by sampling."""
from math import gcd, prod
from fractions import Fraction
from sympy import divisors, factorint, isprime, primerange
from monotone_seed import info, step, check
from shared13 import cert, ff

def test(q,w):
    factors=ff(w)
    support={1}
    for r in factors:
        support={h*pow(r,i,q)%q for h in support for i in (0,1,2)}
    return (-pow(4,-1,q))%q in support

def neighbors(p):
    cert(p)
    labels=sorted({t-e for e in (1,-1) for t in divisors(p-e) if t-e>0 and (t-e)%4==3})
    return labels,[(q,i) for q in labels for i,w in enumerate(((p+q)//4,(p*q+1)//4)) if test(q,w)]

def prior(p,f,Q,r):
    cert(p)
    cert(r)
    a=f+4*r,Q+4*r
    e=info(p,*a)[3]
    assert step(p,a,r,1)==(f,Q)
    print('legal prior',p,a,e,(f,Q),check(p,f,Q))

def subcase():
    q=47
    d=102
    squares={pow(x,2,q) for x in range(1,q)}
    base={h%q for h in divisors(d*d)}
    assert base<squares and squares-base=={25,27}
    target=-pow(4,-1,q)%q
    bad={target*pow(h,-1,q)%q for h in squares-base}
    assert bad=={39,10}
    for r in bad:
        allowed=[v for v in range(1,q) if all((4*h*r**i*v**j+1)%q for h in base for i in range(3) for j in range(3))]
        assert allowed==[1]
        c=4*d*r%q
        ts=[t for t in divisors(d*d) if (c+4*t)%q==0]
        assert ts==({26:[17,10404],38:[578]}[c])
        print('residue U,p,F1 witnesses and transfer labels',r,c,ts,[47+4*t for t in ts])
        for t in ts:assert gcd(47+4*t,4*t*d)==1
    for p in (92569,15977641,15011497,560137):
        cert(p)
        n=(p+47)//4
        assert p%24==1 and p%17==4 and n%102==0 and not test(47,n)
        j={26:17,38:578}[p%47]
        assert n*n%j==0 and (n+j)%47==0 and (n+n*n//j)%47==0
        den=n,p*((n+j)//47),p*((n+n*n//j)//47)
        assert sum(Fraction(1,v) for v in den)==Fraction(4,p)
        print('F1 only formula',p,den)
        if p in (92569,15977641):
            for q in (47,55,103,115):
                assert not test(q,(p+q)//4) and not test(q,(p*q+1)//4)
    prior(15011497,1431,103,47)

def formal():
    A=169119117082321561
    B=244159266511480320
    assert gcd(A,B)==1 and (A%24,A%17,A%47)==(1,4,26)
    assert all(B%r==0 for r in primerange(2,18))
    for q in (3,7,11,23,47,55,103,115):
        out=[]
        for m,n in ((1,q),(q,1)):
            w=(m*A+n)//4
            t=m*B//4
            g=gcd(w,t)
            v=w//g
            assert gcd(v,B)==1 and all((t//g)%r==0 for r in factorint(B))
            assert (t//g)%q==0
            assert all((4*h*pow(v,i,q)+1)%q for h in divisors(g*g) for i in range(3))
            assert (n-19*m)%3187
            out.append((g,v%q))
        print('conditional N,M',q,*out)
    cert(3187)
    assert (4*3187+1)==19*671 and gcd(B,3187)==1

if __name__=='__main__':
    p=8697750889
    qs,hits=neighbors(p)
    assert len(qs)==10 and not hits
    print('all neighbor labels missed',p,qs)
    assert (3,0) in neighbors(97)[1]
    prior(p,663,39,2)
    assert test(47,(p+47)//4)
    prior(p,47,8812311,17)
    subcase()
    formal()
