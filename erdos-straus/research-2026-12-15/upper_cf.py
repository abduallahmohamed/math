"""Check the F1 and F2 inverse tests with exact integer continued fractions."""
from math import gcd,isqrt
from sympy import divisors,primerange
from progression import by_product
from dual import pairs

def upper(p,r):
    x,y=p,r
    a0,a,h0,h=0,1,1,0
    while y:
        k,z=divmod(x,y)
        a0,a=a,a0+k*a
        h0,h=h,h0+k*h
        x,y=y,z
        b=r*a-p*h
        if b>0:yield a,h,b

def certificates(p,r,t):
    if r%4!=3 or gcd(r,p)>1:return
    assert t==1 or t==p and r>p
    for a,h,b in upper(p,r):
        c,rem=divmod(r+t,4*h*b)
        if rem:continue
        if t==1:
            assert (a+b)%h==0
            q=(a+b)//h
            assert q==4*a*b*c-p and q*r==p+4*b*b*c
        else:
            assert (a+h)%b==0
            q=(a+h)//b
            assert q*p==4*a*h*c-1
        yield q,a,h,b,c

def direct(p):
    out=set()
    for q in range(3,p,4):
        for a,b,h,c in pairs(p,q,1):
            if a<b or gcd(a,b)>1:continue
            r=4*h*b*c-1
            assert r*q==p+4*b*b*c and (r-1)*q<=2*p
            assert 3*(r-1)<=2*p
            out.add((r,q,a,h,b,c))
    return out

def audit(p):
    D=direct(p)
    R={(r,q,a,h,b,c) for r in range(3,2*p//3+2,4)
       for q,a,h,b,c in certificates(p,r,1) if a>=b and gcd(a,b)==1}
    assert R==D
    M=by_product(p)
    for k,a,h,b,c in M:
        if gcd(a,h)>1:continue
        v=4*h*b*c-p
        assert v>p and gcd(v,p)==1
        assert (k,a,h,b,c) in set(certificates(p,v,p))
    for r in range(p+2,3*p,4):
        for k,a,h,b,c in certificates(p,r,p):
            assert (k,min(a,h),max(a,h),b,c) in M
    return len(D),len(M)

if __name__=='__main__':
    cases=[audit(p) for p in primerange(73,600) if p%24==1]
    print('primes, F1 primitive oriented tuples, M tuples incl. unnormalized',len(cases),*map(sum,zip(*cases)))
    p=409
    assert not any((r+1)%(4*b)==0 and (p+b)//r>=b
                   for b in range(1,isqrt(p//2)+1) for r in divisors(p+b))
    assert not any(h==1 for r,q,a,h,b,c in direct(p))
    for p,r in [(409,7),(27420121,47)]:
        print('F1 p,r and q,a,h,b,c',p,r,list(certificates(p,r,1)))
    assert (59,117,2,1,1) in set(certificates(409,7,1))
