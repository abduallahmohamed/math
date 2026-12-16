"""Finite proof controls for all positive shifts and the residual obstruction."""
from collections import Counter
from fractions import Fraction
from math import gcd,isqrt,prod
from sympy import divisors,divisor_count,isprime
from dual import pairs
from omission import enumerate_hit

def by_product(p):
    out=set()
    for m in range(1,(p+1)//2+1):
        for a in divisors(m):
            d=m//a
            for q in divisors(4*m*a+1):
                if q%4!=3 or (p*q+1)%(4*m):continue
                b=(p*q+1)//(4*m)
                if b<a or (a+b)%q:continue
                k=(a+b)//q
                assert m*k<=(p+1)//2
                out.add((q,a,b,k,d))
    return out

def by_dual(p):
    out=set()
    for k in range(1,(p+1)//2+1):
        for d in range(1,(p+1)//(2*k)+1):
            w=p*p+4*d*k*k
            for u in divisors(w):
                if u*u>w:break
                v=w//u;t=4*d*k
                if (p+u)%t or (p+v)%t:continue
                a=(p+u)//t;b=(p+v)//t
                assert (a+b)%k==0
                q=(a+b)//k
                assert q%4==3 and 4*a*b*d==p*q+1
                out.add((q,a,b,k,d))
    return out

def all_hits(p):
    assert isprime(p) and p%24==1
    R=by_product(p)
    assert R==by_dual(p)
    F={f:set() for f in (1,2,6)}
    for q,a,b,k,d in R:
        u,v=4*a*d*k-p,4*b*d*k-p
        assert (p*a+k)==u*b and (p*b+k)==v*a
        assert q*u==4*a*a*d+1 and q*v==4*b*b*d+1
        if gcd(p,q)==1:F[2].add(q)
        F[6].update(w for w in (u,v) if gcd(p,w)==1)
    for q in range(3,p,4):
        for a,b,k,d in pairs(p,q,1):
            if a>b:continue
            assert (4*a*d*k-1)*(4*b*d*k-1)==1+4*p*d*k*k
            assert (4*a*a*d+p)%q==0 and (p*k+a)%b==0
            F[1].add(q)
    for q in range(3,2*p,4):
        if gcd(q,p)!=1:continue
        for f in (1,2,6):assert (q in F[f])==any(pairs(p,q,f))
    hits=set.union(*F.values())
    for q in hits:
        assert all((q in F[f])==any(pairs(p,q,f)) for f in (1,2,6))
    return hits,F

def test_small_divisors():
    H=Fraction()
    for m in range(1,101):
        H+=Fraction(1,m)
        L=sum(Fraction(2*(m-e),m*(m+1))**2/(e+1) for e in range(m))*m
        assert L==4*H/m-Fraction(6,m+1)<=1
    for n in range(1,1001):
        assert divisor_count(n)<=9*sum(divisor_count(g) for g in divisors(n) if g**3<=n)
    print('local moments and small divisors passed')

if __name__=='__main__':
    test_small_divisors()
    for p in [73,193,1201,2521]:
        hits,F=all_hits(p)
        print('p, all shift count, per family, maximum',p,len(hits),list(map(len,F.values())),max(hits))
        bad={d for q in hits for d in divisors((p+q)//4)}
        neg=[d for d in range(2,p//8,2) if pow(d,(p-1)//2,p)==p-1]
        free=[d for d in neg if d not in bad]
        print('least even nonresidue with no hit anywhere, and one with hit',next(iter(free),None),next((d for d in neg if d in bad),None))
        if p==2521:assert free and len(free)<len(neg)
    p,d=27420121,102
    for q in [335,743,1151,1559]:
        n=(p+q)//(4*d)
        assert q==4*d*n-p
        print('n, q, N hit, M hit',n,q,enumerate_hit(p,q,6),enumerate_hit(p,q,2))
