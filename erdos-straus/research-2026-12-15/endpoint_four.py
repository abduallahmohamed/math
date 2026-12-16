"""Four divisor tests for H|N or N|H, always with f<p."""
from math import isqrt
from monotone_seed import cert, check, info, targets
from sympy import divisors

def scan(p):
    for t in range(1,isqrt((p-1)//2)+1):
        for j,w in enumerate((p+t,p*t+1,4*t+1,p*p+4*t)):
            for f in divisors(w):
                if f>=p or (p+f)%(4*t):
                    continue
                z=(p+f)//(4*t)
                if z<t: # use the smaller index, keep ties
                    continue
                s,a=(z,t) if j<2 else (t,z)
                b,k=(1,a) if j%2==0 else (a,1)
                q,r=divmod(4*s*b*b+1,f)
                assert not r and p+f==4*s*b*k
                check(p,f,q)
                yield (f,q),t,j

def compare(p):
    cert(p)
    seen={pair for pair,t,j in scan(p)}
    goal=set()
    small=0
    for f,q in targets(p):
        if f<p:
            small+=1
            n,_,h,_,_=info(p,f,q)
            if n%h==0 or h%n==0:
                goal.add((f,q))
    assert seen==goal
    print('p, matched endpoint exits, all smaller exits',p,len(seen),small,flush=True)
    return small-len(seen)

if __name__=='__main__':
    assert sum(compare(p) for p in (73,97,193,241,1201,3049,20521))>0
    for p in (9264103016401,5180558176081,1237459129):
        cert(p)
        print('p, first pair, t, index from zero',p,next(scan(p),None),flush=True)
    from lift_gap import S,base
    for p,indices in ((241,(7,)),(11995511761,(11,23))):
        cert(p)
        if p>241: assert p==42*S+base[1]
        assert next(i for i in range(2,p) if pow(i,p//2,p)==p-1)==indices[0]
        for t in indices:
            # No smaller-index requirement, so this tests both orders.
            assert pow(t,p//2,p)==p-1
            for w in (p+t,p*t+1,4*t+1,p*p+4*t):
                assert all(f>=p or (p+f)%(4*t) for f in divisors(w))
        print('p, failed unrestricted indices, first hit',p,indices,next(scan(p)))
        print('first small nonsquare index hit',next((row for row in scan(p) if pow(row[1],p//2,p)==p-1),None))
