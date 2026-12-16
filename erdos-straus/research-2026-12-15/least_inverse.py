"""Exact bounded-residue tests on the inverse modulus. Compare to brute divisors and CF."""
from math import gcd, isqrt
from collections import Counter
from sympy import divisors,primerange
from upper_cf import certificates,upper,direct
from progression import by_product

def least(p,r,t):
    assert r%4==3 and gcd(r,p)==1 and (t==1 or t==p and r>p)
    T=(r+t)//4
    x=-p*T%r
    y=-pow(p,-1,r)*T%r
    out={}
    for j,z in enumerate((x,y) if t==1 else (x,)):
        if z>T or T*T%z:
            if t==p and j==0 and z>T and T*T%z==0:raise AssertionError('F2 bound')
            continue
        d=T*T//z if j else z
        g=gcd(d,T)
        h,b=T//g,d//g
        assert gcd(h,b)==1 and T%(h*b)==0 and (p*h+b)%r==0
        a=(p*h+b)//r
        c=T//(h*b)
        q=(a+b)//h if t==1 else (a+h)//b
        assert gcd(a,h)==1 and a*r==p*h+b
        if t==1:
            assert q*h==a+b and 4*a*b*c==p+q
        else:
            assert q*b==a+h and p*q+1==4*a*h*c and a<=h
        out[d]=(q,a,h,b,c)
    return out

def farey(p,r):
    u,v=-1,0
    for a,h,b in upper(p,r):
        if h>1:
            v=pow(a,-1,h)
            u=(a*v-1)//h
        else:u,v=-1,0
        k,e=divmod(p*v-r*u,b)
        delta=(h-v)*b-h*e
        assert r==(k+1)*h*b-delta
        assert ((r+1)%(4*h*b)==0)==(k%4==3 and delta==1),(p,r,a,h,b,k,e,delta)
        yield a,h,b,k,delta

def verify():
    count=Counter();example={}
    for p in primerange(73,900):
        if p%24!=1:continue
        M=by_product(p)
        for t in [1,p]:
            for r in (range(3,p,4) if t==1 else range(p+2,3*p,4)):
                T=(r+t)//4
                L=least(p,r,t)
                assert set(L.values())==set(certificates(p,r,t))
                assert set(L)=={d for d in divisors(T*T) if (d+p*T)%r==0}
                if t==1:
                    list(farey(p,r))
                    which=tuple(sorted('x' if d<T else 'y' if d>T else '=' for d in L))
                    example.setdefault(which,(p,r,L))
                else:
                    for q,a,h,b,c in L.values():
                        assert (q,a,h,b,c) in M
                        u=4*a*b*c-p
                        assert (u*q-1)*r==u+q*p*p+2*p
                        assert u*r-p*p==4*b*b*c
                        if q>=7:assert u==(p*p+r-1)//r
                count[1 if t==1 else 2,len(L)]+=1
    print('family, number of candidates, count',sorted(count.items()))
    print('one-sided controls',example['x',],example['y',])
    print('double witness',least(3313,31,1))
    assert len(least(3313,31,1))==2 and count[2,1] and count[2,0]
    for p,r in [(313,59),(241,127),(457,167),(601,127)]:
        print('Farey p,r and a,h,b,k,delta',p,r,list(farey(p,r)))
    for p in [409,2521,345601]:
        if p==2521:
            assert all(b!=1 for r,q,a,h,b,c in direct(p))
            assert all(b!=1 for q,a,h,b,c in by_product(p))
        if p==345601:
            matches=[]
            for h in range(1,8):
                for b in range(1,8):
                    for r in divisors(p*h+b):
                        for t in (1,p):
                            if (t==1 or r>p) and (r+t)%(4*h*b)==0:
                                matches.append((h,b,r,t))
            print('box through 7',matches)
            assert matches==[(7,2,279,1)]

if __name__=='__main__':verify()
