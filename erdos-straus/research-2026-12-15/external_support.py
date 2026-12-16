"""Exhaust every H with support in S plus one of the specified primes."""
from external_fibers import p, S, ff, cert, check

def smooth(bound, primes):
    if not primes:
        yield 1
        return
    u=1
    while u<=bound:
        for x in smooth(bound//u,primes[1:]):
            yield x*u
        u*=primes[0]

def count(l):
    if l!=1:cert(l)
    primes=sorted(S|({l} if l>1 else set()),reverse=True)
    kernels=[1]
    for r in primes:
        kernels += [r*d for d in kernels]
    kernels=sorted(d for d in kernels if pow(d,p//2,p)==p-1)
    total=0
    hits=set()
    # Each t is the least positive integer with H|t², so H=t²/g, g|t.
    for t in smooth(p*p,primes):
        if t%37 and (l==1 or t%l):continue
        possible=[g for g in kernels if t%g==0]
        if not possible:continue
        total+=len(possible)
        m=4*t
        a=(-p)%m
        b=(-pow(p,-1,m))%m
        z=t*m
        for x in (a,b):
            # One label x must be at most sqrt(4H+1), hence <4t.
            if (x*x-1)*possible[0]>z:continue
            residue=-z%x
            for g in possible:
                if (x*x-1)*g>z:break
                if g%x!=residue:continue
                d=(z//g+1)//x
                f,Q=(x,d) if x==a else (d,x)
                assert f*Q==z//g+1
                check(p,f,Q)
                hits.add((f,Q,g))
    print(l,total,sorted(hits),flush=True)
    return hits

if __name__=='__main__':
    N=(p+19)//4
    M=(p*1834402931127+1)//4
    assert set(ff(N*M))-S=={10501,12739,53693,11,79561,1375664383}
    for l in [1,10501,12739,53693,11,79561,1375664383]:
        assert not count(l)
    assert count(8450156269)=={(111,15225506791,16900312538)}
