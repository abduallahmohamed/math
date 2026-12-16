"""Check the exact switch and the obstruction to a local Fourier estimate."""
from fractions import Fraction
from math import gcd
from sympy import divisors, mobius
from closure_check import cert
from dual import triple

def ramanujan(t,n):
    # Mobius inversion for exp(2 pi i h n/t) summed over coprime h mod t.
    return sum(int(mobius(t//v))*v for v in divisors(gcd(t,n)))

def one(p,C,Q):
    assert p%24==1 and C%6==5 and Q%8==7
    B=C*Q-1
    m=B//2
    n=(p*Q+1)//8
    assert 8*C*n==p*B+p+C
    hit=n%m==0
    u=m
    while u%2==0:
        u//=2
    assert all(ramanujan(v,n)==ramanujan(v,p+C) for v in divisors(u))
    assert sum(ramanujan(v,n) for v in divisors(u))==u*int((p+C)%u==0)
    assert sum(ramanujan(v,n) for v in divisors(m))==m*int(hit)
    d,e=divmod(p+C,B)
    assert hit==(e==0 and (p+d)%(4*C)==0)
    assert hit==(e==0 and d%4==3)
    if hit:
        assert pow(B,p//2,p)==p-1
        D=n//m
        assert d==4*C*D-p
        den=triple(p,2,(1,B,Q))
        assert sum(Fraction(1,z) for z in den)==Fraction(4,p)
    else:
        den=None
    return B,m,n,n%m,u,d,e,den

def main():
    p=1009
    cert(p)
    assert 5**100*p < 11**100
    lo,hi=42,63
    assert (lo-1)**100<p**54<=lo**100 and hi**100<=p**60<(hi+1)**100
    cand=[(d,(p+d)//20) for d in range(lo,hi+1) if (p+d)%20==0]
    assert cand==[(51,53)] and pow(53,p//2,p)==p-1
    assert not [t for t in divisors(p+5) if lo<=t<=hi]
    print('original range',p,'C=5, (d,j)',cand,'divisors',divisors(p+5))
    for p,C in [(97,5),(313,5),(673,11),(1129,11)]:
        cert(p)
        row=one(p,C,7)
        B,m,n,r,u,d,e,den=row
        assert pow(B,p//2,p)==p-1 and bool(den)==(p in (97,1129))
        print('p C Q',p,C,7,'B m n rem odd(m) d rem_B denominators',row)
        if p==313:
            # All terms of the symmetric truncation |h|<=2 have positive real part.
            assert 0<r and 4*2*r<m
        if p==673:
            assert (p+C)%u==0 and e==0 and r==m//2 and d%4==1
    # Additional consistency check using both successful and failing switches.
    for p in (73,97,241,313,673,1009,1129):
        cert(p)
        for C in range(5,24,6):
            for Q in range(7,64,8):
                if C*Q-1 < p:
                    one(p,C,Q)
    print('Exact switch, signs, odd and full mode sums checked.')
if __name__=='__main__':
    main()
