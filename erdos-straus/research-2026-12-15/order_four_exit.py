"""One-step starts from p+1 and p^2+1.  Exhaust competing support in both orders."""
from math import gcd, isqrt
from external_support import smooth
from sympy import factorint, primerange
from monotone_seed import info, check, step, targets

def starts(p):
    for r in sorted(factorint(p+1)):
        if r==2 or 8*r**3>=p:continue
        f=2*r+1
        u=(f*f+1)//2
        if (p+f)%u==0:
            yield r,u,f,2*u-f

def nonsquares(p,k):
    out=[]
    for l in primerange(3,p):
        if pow(l,p//2,p)==p-1:
            out.append(l)
            if len(out)==k:return out
    raise AssertionError()

def supported(p,primes):
    # All factors except nu are positive, so nu divides the squarefree kernel.
    nu,=[l for l in primes if pow(l,p//2,p)==p-1]
    rest=sorted(primes-{nu})
    hits=set()
    n=0
    for j in smooth(p*p//nu,sorted(primes,reverse=True)):
        t=nu*j
        n+=1
        a=(-p)%(4*t)
        b=(-pow(p,-1,4*t))%(4*t)
        if min(a,b)**2>4*t*t//nu+1:continue
        kernels=[nu]
        for l in rest:
            if t%l==0:kernels += [l*g for g in kernels]
        for g in kernels:
            h=t*t//g
            z=4*h+1
            for i,x in enumerate((a,b)):
                if x*x>z or z%x: continue
                f,Q=(x,z//x) if i==0 else (z//x,x)
                assert (p+f)%(4*t)==0 and (f*Q-1)//4==h
                assert info(p,f,Q)[3]==0
                hits.add((f,Q,h))
    return n,hits

if __name__ == '__main__':
    for p in (605809,182366209):
        assert p%24==1 and all(p%i for i in range(2,1+isqrt(p)))
        nu,=nonsquares(p,1)
        support=set(factorint(p*p-1))|{nu}
        print('p, least nonsquare, allowed primes',p,nu,sorted(support))
        for r,u,f,Q in starts(p):
            assert gcd(r,u)==1 and (p+1)%r==0 and (p*p+1)%u==0
            assert (p+f)%(4*r*u)==0 and (f*Q-1)//4==r*u
            start=f+4*r,Q+4*r
            err=info(p,*start)[3]
            assert err and step(p,start,r,1)==(f,Q)
            print('r,u,start,error,hit,denominators',r,u,start,err,(f,Q),check(p,f,Q))
        assert list(starts(p))==[(29,1741,59,3423)]
        n,hits=supported(p,support)
        print('t tested and competitors',n,sorted(hits))
        if p==605809:
            assert (71,31,550) in hits
        else:
            assert n==1668826 and not hits
    assert not list(starts(73))
    print('73 fails this rule but has',check(73,7,3))

    # Stop the disjunction: support on the two neighbors and nu,
    # or a shared odd prime of p²+1 anywhere in H, including swaps.
    p=26041
    z=(p*p+1)//2
    for prime in (p,z):
        assert prime>1 and all(prime%i for i in range(2,isqrt(prime)+1))
    nu,=nonsquares(p,1)
    support=set(factorint(p*p-1))|{nu}
    n,competitors=supported(p,support)
    assert nu==13 and not competitors
    exits=targets(p)
    assert (3,23) in exits and len(exits)==54
    for f,Q in exits:
        N,M,H,e,_=info(p,f,Q)
        assert not e and N<z and gcd(z,H)==1
        assert set(factorint(H))-support
    print(p,'prime odd part',z,'rows',n,'exits',len(exits),'unrestricted',check(p,3,23))
