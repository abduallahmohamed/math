"""Stop at a true simultaneous two-position miss on each residual branch."""
from math import gcd
from shared13 import cert
from sympy import divisors, isprime
from least43gap import analyze,check
def good(n,f,t):
    return [(h,i) for h in divisors(n*n) for i in range(3)
            if (4*h*t**i+1)%f==0 and 8*gcd(h,n*n//h)*(t if i==1 else 1)>f]
def test(v0,b):
    n=1190*b
    for i in range(100000):
        v=v0+2310*i
        w=(57*v+2)//35
        u=w//b
        p=7752*v-167
        if not all(map(isprime,(v,u,p))):continue
        if good(1938,167,v) or good(n,439,u):continue
        for x in [v,u,p]:cert(x)
        assert (p+439)//4==n*u and (p+167)//4==1938*v
        for f in [167,439]:
            N=(p+f)//4
            hits=[(h,gcd(h,N*N//h)) for h in divisors(N*N) if (4*h+1)%f==0]
            assert hits and all(8*s<=f for h,s in hits)
            print('miss',p,v,w,f,hits)
        for f in range(3,440,4):
            N=(p+f)//4
            for h in divisors(N*N):
                if (4*h+1)%f:continue
                Q=(4*h+1)//f
                if analyze(p,f,Q)[4]<2:
                    check(p,f,Q)
                    print('other exit',f,Q)
                    return
        return
    print('no control',v0)
for v,b in [(299,1),(1979,11)]:test(v,b)
