"""A deterministic interval of shifts with a nonsquare, large cofactor and many ratios."""
from math import isqrt,prod
from sympy import primerange, jacobi_symbol, isprime
from omission import enumerate_hit,factors
from cap import reach

def construct(p,nu,L,J):
    B=2**J
    assert p%24==1 and 8*L<p and 4*L*L<=p and B*B<=4*L
    X=L//(nu*B)
    pos={}
    for s in primerange(X//2+1,X+1):
        if s==nu:continue
        u=s if pow(s,(p-1)//2,p)==p-1 else nu
        d=B*s*(1 if u==s else nu)
        while 2*d<=L:d*=2
        assert L<2*d<=2*L
        start=4*L+3
        q=start+4*((-(p+start)//4)%d)
        w=(p+q)//4
        assert start<=q<8*L and w%d==0 and jacobi_symbol(u,q)==-1
        assert w//max(factors(w))>L//2
        linear={pow(2,k,q)*v%q for k in range(-J,J+1) for v in (1,u)}
        assert len(linear)==4*J+2 and linear<=reach(q,factors(w))
        pos.setdefault(q,[]).append(s)
    for q,S in pos.items():
        assert prod(S)<p and prod(S)>(X/2)**len(S)
    return pos

if __name__=='__main__':
    controls={};total=0
    with open('big.check') as fp:
        for line in fp:
            p=int(line.split()[0]);assert isprime(p)
            nu=next(s for s in primerange(2,500) if pow(s,(p-1)//2,p)==p-1)
            for J in (1,2,3):
                L=4*nu*(2**J)
                if 4*L*L>p:continue
                [(q,S)]=construct(p,nu,L,J).items()
                assert S==[3]
                total+=1
                n=enumerate_hit(p,q,6)
                m=enumerate_hit(p,q,2)
                controls.setdefault((n,m),(p,nu,L,J,q))
            if len(controls)==4:break
    assert (False,False) in controls and (True,True) in controls
    print('stop after four hit/miss combinations; shifts checked',total)
    print('N/M results and p,nu,L,J,q',sorted(controls.items()))
    p=6541736041
    nu=next(s for s in primerange(2,500) if pow(s,(p-1)//2,p)==p-1)
    R=construct(p,nu,15000,3)
    print('multiple choices control p,nu,primes,shifts',p,nu,sum(map(len,R.values())),len(R))
    p=27420121;q=743
    for w in ((p+q)//4,(q*p+1)//4):
        S=reach(q,factors(w))
        assert q-1 not in S
        if w==(p+q)//4:assert (-p)%q not in S
        print('miss control W, factors, signed reach',w,factors(w),len(S))
