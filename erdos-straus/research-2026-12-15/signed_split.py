"""Can an auxiliary signed decomposition of a label force the exit?"""
from math import isqrt
from sympy import divisors, isprime
from monotone_seed import check,info

def split(p):
    for m in range(1,isqrt(p+1)+2):
        for x in (m,-m):
            if x%4 not in (0,3):continue
            for n in divisors(p+x):
                if n<m:continue
                for y in (n,-n):
                    if (x+y)%4!=3 or x+y<1 or (p+x+y)%(m*n):continue
                    a,b=(x,y) if x%4 else (y,x)
                    yield a,b//4

def win(p,f):
    n=(p+f)//4
    return next(((4*h+1)//f for h in divisors(n*n) if (4*h+1)%f==0),None)

def cubic(p):
    """Return each signed (a,j,k) with f=a+4j admissible. The signs are on a,j."""
    out=set()
    def emit(a,j,k):
        f=a+4*j
        if a%4==3 and f>0 and k>0 and 4*abs(a*j)*k==p+f:
            assert f<p and 2*abs(a*j)*k<p
            s=1 if a*j>0 else -1
            assert pow(abs(a*j),p//2,p)==(-s)%p
            out.add((a,j,k))
    n=1
    while 2*n**3<p:
        for e,d in ((1,1),(1,-1),(-1,1)):
            if e*n%4==3:
                w=(p+e*n)//4
                for j in divisors(w):
                    k,r=divmod(w//j+d,n)
                    if not r:emit(e*n,d*j,k)
            w=p+4*d*n
            for a in divisors(w):
                k,r=divmod(w//a+e,4*n)
                if not r:emit(e*a,d*n,k)
            w=n*p+e*d
            for l in divisors(w):
                a,r=divmod(l+d,n)
                j,s=divmod(w//l+e,4*n)
                if not r and not s and a>0 and j>0:emit(e*a,d*j,n)
        n+=1
    return out

def transfer(p,q):
    n=(p+q)//4
    js=[j for j in divisors(n*n) if (n+j)%q==0]
    for j in js:
        f=q+4*j
        assert win(p,f) is None
        assert all((4*h+1)%f for h in divisors(((p*f+1)//4)**2))
    print('exhausted F1 offsets on both sides',p,q,js)

if __name__=='__main__':
    for p in (92569,15977641):
        transfer(p,47)
    for p in (73,97,193,241,2521,3049,85369,297049,182366209,8697750889):
        assert isprime(p) and p%24==1
        rows=cubic(p)
        assert {(a,j) for a,j,k in rows}==set(split(p))
        winners=[(a,j,k,a+4*j,Q) for a,j,k in sorted(rows) if (Q:=win(p,a+4*j))]
        print('p, count of candidates, first witness in each sign',p,len(rows),
              [next((row for row in winners if e*row[0]>0 and d*row[1]>0),None)
               for e,d in ((-1,1),(1,1),(1,-1))],flush=True)
        if p in (193,2521):
            assert all(a<0 for a,j,k,f,Q in winners)
        if p==241:
            assert (35,1,2) in rows and win(p,39) is None
        if p==297049:
            assert len([a for a,j,k in rows if a<0])==13
            assert not any(a<0 for a,j,k,f,Q in winners)
            assert (19,23,170,111,63) in winners
        if p==97:
            for f in (39,243):
                assert info(p,f,7)[3]==0
                assert not any(a+4*j==f for a,j,k in rows)
        for a,j,k,f,Q in winners:
            check(p,f,Q)

    assert isprime(937) and isprime(251) and info(937,67,15)[0]==251
    assert check(937,67,15)==(251,3514,3292618)
    assert not any(a+4*j==67 for a,j,k in cubic(937))
    for p in (73,97,193,241,2521,3049,85369,297049):
        rows=cubic(p)
        # Independent inverse test using squares, scanning all first labels.
        expected={(a+4*j,abs(a*j),1 if a*j>0 else -1) for a,j,k in rows}
        observed=set()
        for f in range(3,p,4):
            for v in divisors((p+f)//4):
                for sign in (1,-1):
                    d=f*f-16*sign*v
                    if d>=0 and isqrt(d)**2==d:observed.add((f,v,sign))
        assert observed==expected and len(expected)==len(rows)
    rows=cubic(2521)
    full=[]
    for a,j,k in rows:
        f=a+4*j
        for t in divisors(k*k):
            assert all((4*t*abs(a)**i*abs(j)**l+1)%f for i in range(3) for l in range(3))
        full.extend((a,j,k,h,(4*h+1)//f) for h in divisors((a*j*k)**2) if (4*h+1)%f==0)
    assert full==[(-1,6,106,477,83)]
    print('2521 requires a proper split of 6',full)
    from sympy import factorint
    from math import prod
    for p in (193,2521,85369,297049):
        good=[]
        for a,j,k in sorted(cubic(p)):
            f=a+4*j
            for h in divisors((a*j*k)**2):
                if (4*h+1)%f:continue
                g=prod(r for r,e in factorint(h).items() if e%2)
                by_partition=any(h%(v*v)==0 and k*k%(h//(v*v))==0 for v in divisors(abs(a*j)))
                assert by_partition==(k%g==0)
                if by_partition:good.append((f,h,k,g))
        print('p, successful f,H,k,D with D dividing k',p,good)
        assert good
        if p==85369:assert not any(isprime(g) for f,h,k,g in good)
        if p==297049:assert not any(isprime(f) for f,h,k,g in good)
