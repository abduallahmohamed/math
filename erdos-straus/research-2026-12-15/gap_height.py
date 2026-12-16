"""Third pass for |b-k|. Check actual orientations even when the product vanishes."""
from paired_height import rows,check,isqrt,divs,cert
from math import gcd

def gap(p,s,d):
    for f in divs((p+1)**2+4*s*d*d):
        if f>=p or (p+f)%(4*s):continue
        a=(p+f)//(4*s)
        z=isqrt(d*d+4*a)
        if z*z!=d*d+4*a:continue
        assert (z-d)%2==0 and z>d
        b,k=(z-d)//2,(z+d)//2
        l,r=4*s*b*b+1,4*s*k*k+1
        assert (l*r)%f==0
        yield f,b,k,l,r

def three(p,s,q):
    lim=isqrt((p*q+1)//(8*s*(q-2)))
    for _,_,f,Q,b,k in rows(p,s,q,lim):
        yield f,Q,b,k
    for d in range(lim+1):
        for f,b,k,l,r in gap(p,s,d):
            if b<=lim:continue
            for u,v,w in [(b,k,l)]+([(k,b,r)] if d else []):
                Q,rem=divmod(w,f)
                if rem or Q<q:continue
                check(p,f,Q)
                yield f,Q,u,v

def replay(p,s,q):
    full={(f,Q,b,k) for _,_,f,Q,b,k in rows(p,s,q)}
    new=list(three(p,s,q))
    assert len(new)==len(set(new)) and set(new)==full
    t=isqrt((p*q+1)//(8*s*(q-2)))
    return sorted(row for row in new if min(row[2:])>t)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    from sympy import isprime
    extra=bad=None
    for p in range(73,20000,24):
        if not isprime(p):continue
        cert(p)
        for s in range(1,25):
            if pow(s,p//2,p)!=p-1:continue
            q=-pow(p,-1,4*s)%(4*s)
            for q0 in sorted({3,q}):
                h=replay(p,s,q0)
                if not extra and any(b!=k for f,Q,b,k in h):
                    extra=p,s,q0,h
                    print('third pass required',extra,flush=True)
            if not bad:
                limit=isqrt((p*q+1)//(8*s*(q-2)))
                for d in range(1,limit+1):
                    for f,b,k,l,r in gap(p,s,d):
                        if l%f and r%f and b>limit:
                            bad=p,s,q,d,f,b,k,gcd(l,f),gcd(r,f)
                            print('split',bad,flush=True)
                            break
                    if bad:break
            if bad and extra:break
        if bad and extra:break
    for p,s,q in [(73,11,3),(241,11,3),(1201,23,3),(3049,11,3)]:
        print('extra',p,s,q,replay(p,s,q))
