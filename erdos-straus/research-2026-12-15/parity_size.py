"""Verify both stabilizer cases for the N target, including exact target checks."""
from common_prime import signed,cert,ff,divs,Counter
from math import gcd

def verify(p,f):
    cert(p)
    assert p%24==1 and f%4==3 and len(set(ff(f)))==1 and gcd(p,f)==1
    N=(p+f)//4
    F=ff(N)
    K={i*i%f for i in range(1,f) if gcd(i,f)==1}
    P=[r for r in F if r%f in K]
    X=[-r%f for r in F if r%f not in K]
    n=len(X)
    assert n%2==(p%f not in K)
    S=signed(F,f)
    win=(-p%f in S)
    assert win==any((4*v+1)%f==0 for v in divs(N*N))
    if win:return ('exit',n)
    J={x for x in S if all(x*y%f in S for y in S)}
    k=len(J&K)
    d=len(K)//k
    b=len({pow(v,k,f) for v in signed(P,f)})
    assert d>=3 or not n
    if f-1 in J:
        t=sum(r%f not in J for r in F)
        assert 1+2*t<=d-2
        return ('collapsed',n,1+2*t,d-2)
    if not n:return ('all positive',0)
    Y=[pow(v,k,f) for v in X]
    assert 1 not in Y
    c=max(Counter(min(y,pow(y,-1,f)) for y in Y).values())
    m=min(n//2,n-c)
    bound=d-2 if n%2 else d-1 if p%f in J else d-3
    cost=b+n-1+2*m
    assert cost<=bound
    return ('split',n,cost,bound)

if __name__=='__main__':
    for p,f in [(73,7),(241,11),(2521,11),(60601,11),(118801,19),(12841,11),
                (73,27),(433,19),(433,67),(193,23),(35401,19),(27420121,27),(1433771161,27)]:
        print(p,f,verify(p,f))
