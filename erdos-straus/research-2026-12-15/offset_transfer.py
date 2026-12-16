"""Check the common divisor transfer identity. Cases with zero coefficient are retained."""
from prefix_exit import cert,targets,divs,check,ff
from math import gcd
from sympy import primerange
from collections import Counter
def inspect(p,f,Q,u,v,d):
    H=(f*Q-1)//4;N=(p+f)//4;z=gcd(N,H)
    b,k,s=H//z,N//z,z*z//H
    assert (u*p+v)%d==(p*b+k)%d==0
    if u*k==v*b:
        assert (u,v)==(b,k)
        return 'same'
    h=(u*p+v)//d
    t,r=divmod(abs(u*k-v*b),d)
    x=min(u*k,v*b)
    assert r==0 and 2*s*x*t<v*h
    V=4*s*x*x+v*v;E=h*h+4*s*t*t;A=4*s*x*t-v*h
    assert u*v*f==A*d+V
    r=gcd(d,f)
    assert V%r==0 and E%(f//r)==0
    if A:
        assert d//r<=max(u*v*E,V//r)
        assert max(r,d//r)<=2*u*v**3*h*h and d<=4*u*v**5*h**4
        return 'ordinary'
    if u*k>v*b:
        assert v==1 and u==Q
        return 'zero-Q'
    assert u==1 and f*v==v*v+4*s*k*k
    return 'zero-complement'

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    cases=Counter();examples={}
    for p in primerange(73,450):
        if p%24!=1:continue
        cert(p)
        for f,Q in targets(p):
            if f>=p:continue
            H=(f*Q-1)//4;N=(p+f)//4;z=gcd(N,H);b=H//z;k=N//z
            for u in range(1,12):
                for v in range(1,12):
                    if gcd(u,v)!=1:continue
                    for d in divs(gcd(u*p+v,p*b+k)):
                        c=inspect(p,f,Q,u,v,d)
                        cases[c]+=1
                        examples.setdefault(c,(p,f,Q,u,v,d))
    print(cases,examples)
    assert len(cases)==4
    for p in [143271361,1850657041,179156881,200833921]:
        cert(p);R=(5*p+1)//66;cert(R)
        assert 66*R==5*p+1 and R%20==11
        assert next(i for i in range(2,p) if pow(i,p//2,p)==p-1)==11
        assert all((p+f)%20 for f in divs(5*p+1))
        print('excluded p,R',p,R)
    p=143271361
    for f,Q in [(7,179),(7,150419)]:
        H=(f*Q-1)//4;N=(p+f)//4;z=gcd(N,H);b=H//z;k=N//z
        print('p f Q b k gcd',p,f,Q,b,k,gcd((5*p+1)//6,p*b+k),check(p,f,Q))
