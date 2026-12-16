"""Classify two constructive rules at a fixed 2-adic prescription.
Arithmetic local data, no simultaneous primality hypothesis in the enumeration.
"""
from math import gcd
from sympy import divisors, isprime
from monotone_seed import check,step
from sympy.ntheory.modular import crt

def candidates(nu,d=1):
    assert isprime(nu) and nu>5 and 57%nu
    for side,delta in [('Y',d),('H',16*d)]:
        base=max(114,2*delta*nu)
        Z=2*nu*(delta*(2*nu+4)+4)
        L=114*(nu+Z//base+1)
        bound=max(base,57*Z+delta*nu*L)
        C=4
        while C<=bound and (d%2 or C==4):
            D2=d&-d
            Dodd=d//D2
            p0=int(crt([C*D2,Dodd],[57,4])[0])
            for h in range(-p0*pow(nu,-1,C*d)%(C*d),delta*((C+delta)*nu+4)+4*C+1,C*d):
                if h%nu==0 or (nu*h+57)%(C*D2) or (nu*h+4)%Dodd:continue
                for m in divisors(nu*h+4):
                    if m%2==0 or gcd(C*m//4,d)>1 or (C*m+delta)%h or (nu*h+4)%(Dodd*m):continue
                    a,b=((C*m//4,d) if side=='Y' else (d,C*m//4))
                    c=-b*pow(a,-1,nu)%nu
                    if pow(c,nu//2,nu)!=nu-1:continue
                    k=(C*m+delta)//h
                    l=(nu*h+4)//m
                    z=k*l-C*nu
                    assert z>0 and z*h==delta*l+4*C and (57*z+delta*nu*l)%C==0
                    if C>base:assert z<=Z and l<=L
                    yield side,C//4,m,h,c
            C*=2


def validate(row):
    d,side,w,m,h,c=row
    a,b=(w*m,d) if side=='Y' else (d,w*m)
    f=37*h
    p,M=map(int,crt([max(32,4*w*(d&-d)),37,3*m*h*(d//(d&-d))],[57,c,4]))
    if p<f:p+=M*(1+f//M)
    assert p%24==1 and (p+f)%(4*a*b)==(a*p+b)%f==0
    Q=(a*((p+f)//b)+1)//f
    check(p,f,Q)
    from sympy import factorint
    H=(f*Q-1)//4
    r=min(factorint(H))
    assert step(p,(f+4*r,Q+4*r),r,1)==(f,Q)
    return f

if __name__=='__main__':
    rows=[(d,*r) for d in divisors(24) for r in candidates(37,d)]
    print('d, side, w, m, h, required p mod 37, label f')
    for r in rows:print(*r,validate(r))
    print('rules',len(rows))
    print('classes',sorted({r[-1] for r in rows}))
    print('missed',[c for c in range(1,37) if pow(c,18,37)==36 and not any(r[-1]==c for r in rows)])
