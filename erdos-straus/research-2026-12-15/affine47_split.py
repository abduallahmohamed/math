"""Exact normalized a=2 search. The three sides are ordered only for efficiency."""
from math import gcd
from sympy import divisors,integer_nthroot,isprime
from shared13 import ff,cert
from least43gap import check

def cap(p):
    R=int(integer_nthroot(2*p,3)[0])
    while (R+1)**3-3*(R+1)<=2*p:R+=1
    return R

def solve(p):
    R=cap(p)
    assert p%24==1 and R**3-3*R<=2*p<(R+1)**3-3*(R+1)
    for m in range(1,R+1,2):
        for d in divisors(2*p+m):
            if (p+d)%(8*m)==0:
                b=(2*p+m)//d
                yield (b,m,(p+d)//(8*m))
        if m%8==7:
            for s in divisors((p+m)//8):
                c=(p+m)//(8*s)
                if (16*s+1)%m==0 and c%2==1:
                    yield (c*((16*s+1)//m)-2,c,s)
            for b in divisors((p*m+1)//8):
                if b%2==1 and (b+2)%m==0:
                    yield (b,(b+2)//m,(p*m+1)//(8*b))

def verify(p,ans):
    b,c,s=ans
    assert b%2 and c%2 and (b+2)%c==0
    Q=(b+2)//c
    d=8*s*c-p
    assert Q%8==d%8==7 and 8*s*b==p*Q+1
    assert check(p,d,Q)==(2*s*c,s*b*c,2*p*s*b)
    return d,Q
if __name__=='__main__':
    for p in (22547817889,44952024049,67472783569):
        cert(p)
        ans=next(solve(p))
        print(p,ans,verify(p,ans))
    p=67472783569
    assert all(not any((p+d)%(8*c)==0 for d in divisors(2*p+c)) for c in range(1,25,2))
    print('first c',25,verify(p,(1773,25,337744475)))
    for p in range(289,10**6,840):
        if isprime(p) and next(solve(p),None)==None:
            cert(p)
            print('broad gap',p,cap(p))
            break
    # Different bound and independent exhaustion, including both orientations.
    from math import isqrt
    p=93688849
    cert(p)
    assert (p%840,p%16,p%23)==(289,1,5)
    cert((p+23)//24)
    assert all(pow(z,23,47)==1 for z in ff((p+47)//4))
    for q in [3,7,15,23,47]:
        for w in [(p+q)//4,(p*q+1)//4] if q!=47 else [(p+q)//4]:
            assert all((4*h+1)%q for h in divisors(w*w))
    assert next(solve(p),None)==None
    K=isqrt((7*p+1)//40)
    for c in range(1,K+1,2):
        assert all((p+d)%(8*c) for d in divisors(2*p+c))
    for s in range(1,K+1):
        assert all(d%8!=7 or (p+d)%(8*s) or (p+d)//(8*s)%2==0 for d in divisors(16*s+1))
    print('23/47 gap',p,cap(p),K,'alternate',check(p,71,11))
    p=67472783569
    hits=sorted(set(solve(p)))
    assert len(hits)==5
    for b,c,s in hits:
        d,Q=verify(p,(b,c,s))
        assert len(ff(s))>1 and (d+p-8*s)%(16*s)==0
        print('narrow',b,c,s,ff(s),d,Q)
