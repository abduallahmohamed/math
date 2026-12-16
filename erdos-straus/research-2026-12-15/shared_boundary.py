"""Check the shared-divisor bound, the h=1 guard and the Pell family."""
from math import gcd
from monotone_seed import check, info
from split289 import divisors
from shared13 import cert


def row(p, f, Q, S):
    n,M,H,e,_ = info(p,f,Q)
    H2 = M*M//H
    B = 4*S
    d,q = f%B,Q%B
    h = (d*q-1)//B
    assert e==0 and S>=16 and max(d,q)<B<min(f,Q) and f<p
    assert d*q==1+B*h and h>=1
    assert H%S==H2%S==n%S==0 and (n*n//H)%S==0
    assert (p+B+d)**2>=B*((B+d)*(B+q)-1)
    assert p*p>B**3
    check(p,f,Q)
    return h,gcd(H,H2)


def first(p,S):
    B=4*S
    assert gcd(B,p)==1
    d,q=(-p)%B,(-pow(p,-1,B))%B
    for label,content,side in [(d,(p+d)//B,'N'),(q,(p*q+1)//B,'M')]:
        for h in divisors(content**2):
            other,rem=divmod(B*h+1,label)
            if not rem:
                f,Q=(label,other) if side=='N' else (other,label)
                check(p,f,Q)
                _,M,H,_,_=info(p,f,Q)
                assert H%S==0 and (M*M//H)%S==0
                return f,Q


if __name__=='__main__':
    p=348769
    cert(p)
    assert row(p,71,91,17)[0]==1 and first(p,17)==(3,23)
    print('h=1 guard',p,first(p,17))
    x,u=1,0
    for j in range(1,7):
        x,u=17*x+24*u,12*x+17*u
        assert x*x-2*u*u==1
        d=x-2
        S=(d*d-1)//8
        f=4*S+d
        p=4*S*(u-1)-d
        assert row(p,f,f,S)==(2,S)
        assert (p%24==1)==(j%2==0)
        assert (p+4*S+d)**2==4*S*(f*f-1)
        print('Pell',j,'p mod 24',p%24,'S',S)
    # Hypothesis control. A first residue may violate the bound for later rows.
    p=30700313741155249
    S=930425316437
    cert(p)
    cert(S)
    assert (4*S)**3>p*p and first(p,S) is not None
    print('prime lift',p,'S',S,'first',first(p,S))
    # Both alternatives in the new disjunction are needed for a given S.
    for p,S,pair,miss in [(2689,71,(435,79),'N'),(1129,41,(19,423),'M')]:
        cert(p)
        cert(S)
        B=4*S
        d,q=(-p)%B,(-pow(p,-1,B))%B
        assert B**3>p*p and first(p,S)==pair
        label,content=(d,(p+d)//B) if miss=='N' else (q,(p*q+1)//B)
        assert all((B*h+1)%label for h in divisors(content**2))
        print('one-sided',p,S,pair,'miss',miss,label,'content',content)
