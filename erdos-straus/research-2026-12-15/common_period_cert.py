"""Pure integer proof of the Q=31395 counterexample. No primality oracle."""
from math import isqrt,gcd,prod
from pathlib import Path

def prove(n,l):
    # A witness gives a divisor l^210 of every prime factor minus one.
    assert l in (2,3)
    D=l**210
    assert (n-1)%D==0 and n<D**3
    a=next(i for i in range(2,1000) if pow(i,n-1,n)==1 and gcd(pow(i,(n-1)//l,n)-1,n)==1)
    # Composite n would be (cD+1)(eD+1), c,e>=1 and ce<D.
    T=(n-1)//D
    for s in range(T%D,D+1,D):
        ce=(T-s)//D
        disc=s*s-4*ce
        assert ce<=0 or disc<0 or isqrt(disc)**2!=disc
    print('certified decimal digits, base, order witness',len(str(n)),l,a)

q=31395
unit={r for r in range(1,q) if gcd(r,q)==1}
K={r*r%q for r in unit}
def key(x):
    return (x%3,x%5,pow(x,3,7),pow(x,3,13),pow(x,11,23))
N={v for v in unit if key(v)==key(1)}
def support(seq):
    S={1}
    for v in seq:S={x*y%q for x in S for y in (1,v%q,pow(v,-1,q))}
    return S
def A(seq):
    D={1}
    for v in seq:D={x*y%q for x in D for y in (1,v%q,v*v%q)}
    return D&K

if __name__=='__main__':
    _,_,b,p=Path(__file__).with_name('common_period_seek.log').read_text().strip().splitlines()[-1].split()
    b,p=int(b),int(p)
    prove(b,2);prove(p,3)
    D=[211,991,8191,35491,36871]
    V=[673,347,607,887]
    u=251
    for a in D+V+[u]:
        assert all(a%d for d in range(2,isqrt(a)+1))
    F=D*4+V+[u,b]
    assert p%24==1 and (p*q+1)==4*prod(F)
    assert q==3*5*7*13*23 and len(unit)==32*len(K)
    assert len(K)==396 and len(N)==99 and N<=K
    assert key(u)==key(b)==(2,1,6,12,22) and -u%q in K and q-1 not in K
    assert A(D)==N and len(D)<=6 and len(V)<=6
    assert all(len(A([v]))==2 and key(v*v)==(1,4,1,1,1) for v in V)
    assert key(prod(V))==(1,4,1,12,1) and prod(V)%q in A(V)
    S=support(F)
    print('N,K,S,contains minus one',len(N),len(K),len(S),q-1 in S)
    assert q-1 not in S
    # The previous wrong inert choice yields a hit, checking the sign test.
    assert q-1 in support(D*4+V+[521,257305571])
