"""Finite part of the mixed-label test. Uses only integer operations."""
from math import gcd
from monotone_seed import check, info, step
from common_prime import cert


def candidates(L):
    # a=min(x,y), b=max(x,y), C=c*m = ceil(L/(4a)).
    assert L>=11 and L%2
    for a in range(1,L//2+1):
        if gcd(a,L)>1: continue
        C=L//(4*a)+1
        t=(-pow(8*a*a,-1,L))%L
        for rev,c in ((False,t),(True,(4*t)%L)):
            if C%c:continue
            m=C//c
            b,rem=divmod(L*a+m,4*C*a-L)
            if rem or b<a or gcd(a,b)!=1:continue
            x,y=(b,a) if rev else (a,b)
            s,r=divmod(x+y,m)
            n,r2=divmod(2*x+y,L)
            if r or r2 or gcd(s,L)>1:continue
            assert 4*c*x*y==L*s+1 and L*s%4==3
            assert L<=6*s*s+3
            K=c*m*n
            assert K>=2 and 2*x*x+y*y+m*n==(4*K-3)*x*y
            yield x,y,c,m,n,s


def brute(L):
    # Independent enumeration, only for the small controls.
    for x in range(1,L*L+L+1):
        for y in range(1,L*L+L+1):
            if gcd(x,y)!=1 or (2*x+y)%L:continue
            for m in range(1,x+y+1):
                if (x+y)%m:continue
                s=(x+y)//m
                if gcd(s,L)!=1 or (L*s+1)%(4*x*y):continue
                yield x,y,(L*s+1)//(4*x*y),m,(2*x+y)//L,s


def direct(p,x,y):
    cert(p)
    d=143
    assert (p+d)%(4*x*y)==(p*x+y)%d==0
    N=(p+d)//4
    H=N*x//y
    Q=(4*H+1)//d
    R=gcd(N,H)
    assert d*Q==4*H+1 and R==N//y and d<min(p,4*R)
    r=2 if x==2 else 3
    start=(d+4*r,Q+4*r)
    assert R%r==0 and step(p,start,r,1)==(d,Q)
    print('start,error,prime',start,info(p,*start)[3],r)
    print('p,f,Q,R,denominators',p,d,Q,R,check(p,d,Q))


if __name__=='__main__':
    for L in (11,13,17,19,23,25,29,31):
        assert set(candidates(L))==set(brute(L))
    print('independent brute checks passed')
    for L in (11,13,19,19**3,19**5):
        hits=sorted(candidates(L))
        print('L, all (x,y,c,m,n,s)',L,hits)
        if L==13:assert hits==[(2,9,2,1,1,11)]
        if L%19==0:assert not hits
    assert (19**7)**3 > 9*(19**10)**2
    print('cutoff for the 19 example',19**10)
    direct(19801,2,9)
    direct(42992302510081,2,9)
    from sympy import isprime
    p=next(n for n in range(1585,10**7,1584) if n%13==7 and isprime(n))
    direct(p,9,2)
