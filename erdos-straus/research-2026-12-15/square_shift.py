"""Common square test at F1 and F2, checked by inverse reconstruction."""
from math import gcd,isqrt
from sympy import divisors, factorint,primerange
from progression import by_product
from dual import pairs

def components(t):
    z=1
    for r,e in factorint(t).items():z*=int(r)**(int(e)//2)
    return t//(z*z),z

def square_test(p,f,m):
    x,y=(1,p) if f==1 else (p,1)
    for q in divisors(m+x):
        if q%4!=3 or gcd(q,p)>1:continue
        t=(m+x)//q
        n=m*(m+x)-y*t
        if n<0:continue
        s=isqrt(n)
        if s*s!=n:continue
        d,z=components(t)
        assert s%(d*z)==0
        w=s//(d*z)
        assert d*w*w==m*q-y and w<q*z and (q*z-w)%2==0
        a,b=(q*z-w)//2,(q*z+w)//2
        assert a+b==q*z and 4*a*b*d==x*q+y
        yield q,t,m,s

def via_products(p,f):
    if f==1:
        Q=[(q,a,b,z,c) for q in range(3,p,4) for a,b,z,c in pairs(p,q,1)]
    else:Q=by_product(p)
    x,y=(1,p) if f==1 else (p,1)
    out=set()
    for q,a,b,z,c in Q:
        if gcd(q,p)!=1:continue
        t=z*z*c;m=q*t-x;s=z*c*abs(b-a)
        assert s*s==m*(m+x)-y*t and m>0
        if f==2:assert s>0
        out.add((q,t,m,s))
    return out

def by_gap(X,S):
    P=set()
    for s in range(1,S+1):
        for d in divisors(s):
            if components(d)[1]!=1:continue
            for z in divisors(s//d):
                w=s//(d*z)
                for m in divisors(d*w*w+1):
                    q=(d*w*w+1)//m
                    p=d*z*z*q-m
                    if p in X and q%4==3 and gcd(q,p)==1:
                        P.add((p,q,d*z*z,m,s))
    return P

if __name__=='__main__':
    P=[p for p in primerange(73,620) if p%24==1]
    short=set();S=100
    for p in P:
        results=[]
        for f in (1,2):
            R=via_products(p,f)
            vals={m for _,_,m,_ in R}|set(range(1,200))
            assert R=={item for m in vals for item in square_test(p,f,m)}
            if f==2:
                short.update((p,*row) for row in R if row[3]<=S)
            results.append(min(r[2] for r in R))
        print('p, first m on F1 and F2',p,*results)
    assert by_gap(set(P),S)==short and short
    print('reverse gap sets match at S=100',len(short))
    assert not any(list(square_test(577,f,m)) for f in (1,2) for m in range(1,130))
    print('first at p=577',list(square_test(577,2,130)))
