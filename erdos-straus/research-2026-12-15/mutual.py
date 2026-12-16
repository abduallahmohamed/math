"""Normalized unit-factor solutions via mutual divisibility. No general coverage claim."""
from math import gcd,isqrt
from collections import Counter
from sympy import divisors,primerange
from progression import by_product
from dual import pairs

def mutual(p):
    for n in range(1,isqrt(p+1)+2):
        for v in divisors(p+n):
            if v<n or (p+v)%n:continue
            assert gcd(n,v)==1
            h,r=divmod(p+n+v,n*v)
            assert r==0
            for a,b in {(n,v),(v,n)}:
                if b%4!=3:continue
                if a%4==0:
                    yield n,1,b,h*b-1,h,a//4
                if h%4==3:
                    yield n,2,h,a*h-1,a,(h*b-1)//4

def direct(p):
    S=set()
    for q in range(3,p,4):
        for a,b,z,c in pairs(p,q,1):
            if a==1:S.add((1,q,b,z,c))
    for q,a,b,z,c in by_product(p):
        if a==1:S.add((2,q,b,z,c))
    return S

def verify(p,n,f,q,b,z,c):
    assert q%4==3 and 1+b==q*z and b>0 and c>0
    assert 4*b*c==(p+q if f==1 else p*q+1)
    v=q if f==1 else 4*z*c-p
    assert n==min(4*c if f==1 else z,v)

if __name__=='__main__':
    sizes=Counter()
    for p in primerange(73,620):
        if p%24!=1:continue
        S=set()
        for n,f,q,b,z,c in mutual(p):
            verify(p,n,f,q,b,z,c)
            S.add((f,q,b,z,c))
        assert S==direct(p)
        sizes.update(e[0] for e in S)
    print('complete direct matches by family',sorted(sizes.items()))
    total=0;record=(0,0);none=[]
    for p in primerange(73,10**6):
        if p%24!=1:continue
        total+=1
        hit=next(mutual(p),None)
        if not hit:
            none.append(p);break
        verify(p,*hit)
        record=max(record,(hit[0],p))
    print('inputs, misses, maximum first n and one p',total,none,record)
    if not none:
        p=record[1]
        print('record first witness n,f,q,b,z,c',next(mutual(p)))
        assert all(t[0]>=record[0] for t in mutual(p))
    # At p=1, each divisor D of n+1 gives a base pair. Check both orientations.
    for n in range(1,201):
        for D in divisors(n+1):
            u=(n+1)//D
            if (u+1)%n:continue
            h=(u+1)//n
            assert h*n*D-n-D==1
            assert not (3 in (n%4,D%4) and (0 in (n%4,D%4) or h%4==3))
    print('conditional obstruction base classes through 200 verified')
