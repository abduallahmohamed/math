"""Local progression for blocking earlier shifts when the residual stays whole."""
from math import gcd,lcm,prod
from sympy import primerange, factorint, jacobi_symbol
from promotion import budget,forbidden
from hole_blocks import cut,goals,check
from recurrence import modulus

D=23**2*73**2*151
A=24*D
B=(4*D*1171-1)//51
def inputs(k):
    p,r=A*k+B,306*k+1171
    assert 51*p+1==4*D*r and p%24==1
    return p,r

def rows(p):
    for q in range(3,52,4):
        for side in (2,6):
            if q==51 and side==2:continue
            W=(q*p+1)//4 if side==2 else (p+q)//4
            H=1 if q==51 else (q+1)//4
            if (q,side) in ((23,6),(43,2)):H*=13
            assert W%H==0
            yield q,side,W,H

def forms(k):
    p,r=inputs(k)
    return [p,r]+[W//H for q,f,W,H in rows(p)]

def crt(Y):
    assert Y>=151
    a,L=0,1
    for ell in primerange(2,Y+1):
        if D%ell==0:
            v,m=0,ell
        else:
            m=169 if ell==13 else ell
            if ell<=12:
                M=4*lcm(*range(1,13))
                while M%ell==0:
                    m*=ell
                    M//=ell
            t=3 if ell==13 else 1
            g=gcd(A,m)
            assert (t-B)%g==0
            m//=g
            v=(t-B)//g*pow(A//g,-1,m)%m
        a+=L*((v-a)*pow(L,-1,m)%m)
        L*=m
    return a,L

def analyze(Y):
    k,L=crt(Y)
    p,r=inputs(k)
    assert p%51==1 and p%23==9 and p%13==3
    P=prod(primerange(2,Y+1))
    F=forms(k)
    slopes=[b-a for a,b in zip(F,forms(k+L))]
    assert len(F)==27 and all(gcd(f,P)==1 for f in F)
    assert all(s>0 and s%P==0 for s in slopes)
    assert all(gcd(s,f)==1 for s,f in zip(slopes,F))
    assert all(s*g!=t*f for i,(s,f) in enumerate(zip(slopes,F))
               for t,g in list(zip(slopes,F))[:i])
    assert forms(k+9*L)==[f+9*s for f,s in zip(F,slopes)]
    for q,side,W,H in rows(p):
        assert jacobi_symbol(p,q)==jacobi_symbol(W,q)==1
        assert all(jacobi_symbol(j,q)==1 for j in factorint(H))
        assert jacobi_symbol(W//H,q)==1
        assert not cut(W//H,q,forbidden(q,H,goals(q,W,side)),1)
    # The large remainder r is a single block, with the residue of 1171.
    assert r%51==1171%51 and gcd(modulus(51,55),23*73*151)==1
    assert gcd(modulus(51,55),r)==1 or Y<701
    assert budget(D*1171,51,{50})[0]==2
    x=23*73
    assert (x+151*r)%51==0 and x*x*151*r==D*r
    check(p,51,2,D*r,x,151*r,50)
    print('cutoff, k digits, p digits, progression step digits, forms',Y,len(str(k)),len(str(p)),len(str(L)),len(F))
    print('residues of p at 13 23 73 151, r at 51',*[p%j for j in (13,23,73,151)],r%51)
    return k,L

def negative():
    # The naive choice p = 1 at 13 fixes a divisor of the desired residual.
    k=(1-B)*pow(A,-1,13)%13
    assert inputs(k)[1]%13==0
    assert any(jacobi_symbol(13,q)==-1 for q in (7,11,19,31))
    print('naive p=1 at 13 forces 13 | r')
if __name__=='__main__':
    negative()
    for Y in [151,757,2000]:analyze(Y)
