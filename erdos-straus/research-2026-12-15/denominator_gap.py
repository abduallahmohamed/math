"""Independent full enumeration of positive denominator triples for small primes."""
from math import gcd,isqrt
from sympy import divisors,primerange
from progression import by_product
from dual import pairs

def brute(p):
    for i in range(p//4+1,3*p//4+1):
        a,b=4*i-p,p*i
        g=gcd(a,b);a//=g;b//=g
        for e in divisors(b*b):
            if e>b:break
            j,w=divmod(e+b,a);k,z=divmod(b*b//e+b,a)
            if not w and not z and j>=i:
                yield i,j,k

def unpack(p,D):
    U=[x for x in D if x%p]
    V=[x//p for x in D if x%p==0]
    assert len(U) in (1,2)
    if len(U)==1:
        f=1;x,y=1,p
        (Z,), (X,Y)=U,V
    else:
        f=2;x,y=p,1
        (X,Y),(Z,)=U,V
    q,r=divmod(4*Z-y,x)
    assert not r and q%4==3 and gcd(q,Z)==1
    t,r=divmod(X*Y,Z)
    assert not r and q*t==X+Y
    m,s=X+Y-x,Y-X
    assert s>0 and m>0 and s*s==m*(m+x)-y*t
    if f==2 and m*(q*q-1)>=p:assert s==isqrt(m*(m+p)-1)
    return f,q,t,m,s

def build(p,f,q,t):
    x,y=(1,p) if f==1 else (p,1)
    m=q*t-x
    n=m*(m+x)-y*t
    if n<=0:return
    s=isqrt(n)
    if s*s!=n:return
    assert (q*t-s)%2==0
    X,Y,Z=(q*t-s)//2,(q*t+s)//2,(x*q+y)//4
    assert 0<X<Y and X*Y==Z*t
    D=tuple(sorted((Z,p*X,p*Y) if f==1 else (p*Z,X,Y)))
    i,j,k=D
    assert 4*i*j*k==p*(i*j+j*k+k*i)
    assert unpack(p,D)==(f,q,t,m,s)
    return D

def by_families(p):
    out=set()
    for q in range(3,p,4):
        for a,b,z,c in pairs(p,q,1):
            out.add(build(p,1,q,z*z*c))
    for q,a,b,z,c in by_product(p):
        out.add(build(p,2,q,z*z*c))
    return out

def reverse(p,f,S):
    out=set()
    for s in range(1,S+1):
        for t in divisors(s*s):
            if f==2:
                qs=divisors(1+s*s//t)
            else:
                root=isqrt(1+4*t*(p+s*s//t))
                qs=[(1+root)//(2*t)]
            for q in qs:
                if q%4!=3:continue
                if f==2 and p!=q*t-(1+s*s//t)//q:continue
                if f==1 and p!=q*q*t-q-s*s//t:continue
                out.add(build(p,f,q,t))
    return out

if __name__=='__main__':
    seen=[0,0,0];short=[0,0,0];saw_large=False
    for p in primerange(73,601):
        if p%24!=1:continue
        D=set(brute(p))
        assert D==by_families(p)
        for f in (1,2):
            G=[(d,unpack(p,d)) for d in D if unpack(p,d)[0]==f]
            H={d for d,(_,q,t,m,s) in G if s<=80}
            assert H==reverse(p,f,80)
            seen[f]+=len(G);short[f]+=len(H)
            saw_large|=any(q>p for d,(_,q,t,m,s) in G)
    print('brute totals, gaps through 80 by family',seen[1:],short[1:],'shift above p',saw_large)
    assert all(short[1:]) and short[1]<seen[1] and short[2]<seen[2]
    for f,q,t in [(1,11,28),(2,7,101)]:
        if f==1:
            choices=[d for d in brute(577) if unpack(577,d)[0]==1]
            D=min(choices,key=lambda d:unpack(577,d)[3])
        else:D=build(577,f,q,t)
        print('p=577 triple and f,q,t,m,s',D,unpack(577,D))
    W=(2,7,306,5,102)
    assert build(2137,2,7,306)==(1020,1122,2137*((7*2137+1)//4))
    assert W==unpack(2137,build(2137,2,7,306))
    assert 102<isqrt(5*(5+2137)-1)
    for p in [73,193,577,2137]:
        for D in brute(p):
            f,q,t,m,s=unpack(p,D)
            if f!=2:continue
            k=s-m
            u=p-2*k
            assert 0<2*k<p and u%4==3
            X=(p+u)//4
            assert t==u*m-k*k and t*q==p+m and t*(q*u-1)==4*X*X
            assert X*X%t==0
            assert (s==isqrt(m*(m+p)-1))==(t<=2*s+1)
            assert (m*(q*q-1)>=p)==(s>=t)
    print('constant difference identities verified; missed nearest-square witness',W)
