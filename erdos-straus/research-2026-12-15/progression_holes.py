"""Pointwise test on prime powers and sharp bounds on returning positive primes."""
from common_prime import *

def holes(q,L):
    r=ff(q)[0]
    assert q%4==3 and set(ff(q))=={r}
    K={t*t%q for t in range(1,q) if t%r}
    assert all(x%q in K for x in ff(L))
    B=signed(ff(L),q)
    D=K-B
    assert all(x*z%q not in D or x*pow(z,-1,q)%q not in D
               for x in D for z in K if z!=1)
    C=pow(4*L,-1,q)
    allowed={tuple(sorted((-x%q,-y%q))) for x in D for y in D if x*y%q==C}
    return K,sorted(D),sorted(allowed)

def case(p,q,L):
    cert(p)
    M=(p*q+1)//4
    assert M%L==0 and p%24==1
    K,D,allowed=holes(q,L)
    R=ff(M//L)
    neg=sorted(x%q for x in R if x%q not in K)
    miss=not neg or (tuple(neg) in allowed and all(x%q==1 or x%q not in K for x in R))
    assert miss!=hit(M,q)
    print('p q L D allowed residual miss',p,q,L,D,allowed,R,miss)
    if miss and neg:
        for r in R:
            if r%q not in K:continue
            assert r%q==1
            f=pow(q,-1,4*r)
            assert f==3+(r-1)//q*(3*q-1) and f>=6*q+1
            assert (p+f)%(4*r)==0 and q+4*r>=9*q+4
            if p==71233:assert (r,f,q+4*r)==(23,67,103)

if __name__=='__main__':
    case(12841,11,3)
    case(71233,11,3)
    case(193,23,6)
    case(650488317649,43,47*181*23)
    assert holes(43,47*181*23)[2]==[(3,29),(12,18)]
    # Simultaneously negative misses at 11 and 23 have limited multiplicities.
    assert [p for p in range(1,144,24) if ((11*p+1)//4)%9 and
            ((23*p+1)//4)%9 and ((23*p+1)//4)%4]==[1]
