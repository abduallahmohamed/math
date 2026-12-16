"""Test necessity of interior H for retaining the least nonsquare in N."""
from monotone_seed import divs,targets,check,info,cert
from sympy import isprime

def rows(p,r):
    for n in range((p//(4*r)+1)*r,(p+1)//2,r):
        f=4*n-p
        for h in divs(n*n):
            q,rem=divmod(4*h+1,f)
            if not rem:
                check(p,f,q)
                yield f,q

def nu(p):
    return next(i for i in range(2,p) if pow(i,p//2,p)==p-1)

if __name__=='__main__':
    for p in (241,2521,3049):
        cert(p)
        r=nu(p)
        got=set(rows(p,r))
        assert got=={(f,q) for f,q in targets(p) if f<p and (p+f)%(4*r)==0}
        for f,q in sorted(got):
            n,_,h,_,_=info(p,f,q)
            print(p,r,f,q,n,h,'endpoint',n%h==0 or h%n==0)
            if p==2521: assert h%n and n%h
    count=0
    for p in range(73,100000,24):
        if not isprime(p):continue
        r=nu(p)
        if not next(rows(p,r),None):
            print('miss',p,r)
            break
        count+=1
    print('retaining primes below 100000',count)
    p=2521
    r=nu(p)
    hits=set()
    for m in range(p//(4*r)+1,p//(2*r)+1):
        f=4*r*m-p
        D={d%f for d in divs(m)}
        ratios={a*pow(b,-1,f)%f for a in D for b in D}
        for i in range(3):
            y=-r*pow(p*r**i,-1,f)%f
            good=[h for h in divs(m*m) if ((4*m)**i+4*p**i*h)%f==0]
            assert (y in ratios)==bool(good)
            for h in good:
                q,rem=divmod(4*r**i*h+1,f)
                assert not rem
                hits.add((f,q))
                print('f m i h target Q',f,m,i,h,y,q)
    assert hits==set(rows(p,r))
