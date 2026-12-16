"""Verify the two affine sources, the sharp size bound controls and split test."""
from math import gcd
from shared13 import ff,cert
from least43gap import info,check,step
from sympy import divisors

def verify(p,a,b,c,s):
    assert gcd(a,b)==1 and (a+b)%c==0 and 4*a*b*s==p*((a+b)//c)+1
    Q=(a+b)//c
    f=4*s*b*c-p
    d=4*s*a*c-p
    assert f*a==p*b+c and d*b==p*a+c
    assert check(p,f,Q)==(s*b*c,s*a*c,p*s*a*b)
    assert check(p,d,Q)==(s*a*c,s*b*c,p*s*a*b)
    assert info(p,f,Q)[2]==s*b*b and info(p,d,Q)[2]==s*a*a
    r=ff(s)[0]
    start=d+4*r,Q+4*r
    assert step(p,start,r,1)==(d,Q)
    print('p,a,b,c,s',p,a,b,c,s,'f,d,Q',f,d,Q,'predecessor',start,'error',info(p,*start)[3])
    return d,Q

def sign_controls():
    assert pow(2,23,47)==1 and pow(2,-4,47)==3 and pow(2,12,47)==7
    assert {h%47 for h in divisors(84**2)}=={i*i%47 for i in range(1,47)}
    for p in (22547817889,44952024049):
        cert(p)
        A=(p+23)//24
        assert p%840==289 and p%16==1 and (p+47)%336==0
        minus,plus=ff(A-1),ff(A+1)
        bad=[r for r in minus+plus if pow(r,p//2,p)==p-1]
        assert bad==([] if p==22547817889 else [73,281])
        assert [r for r in plus if pow(r,23,47)==46]==bad
        assert gcd(A-1,A+1)==2
        print('p, A−1 factors, A+1 factors, negatives',p,minus,plus,bad)
        if bad:
            assert (A+1)%1022==0 and (87*p+1)%(4*1022)==0
            assert info(p,47,87)[2]==1022
            check(p,47,87)
        else:
            assert not any((4*h+1)%47==0 for h in divisors((6*(A+1))**2))
        for c in (1,3):
            ds=[d for d in divisors(2*p+c) if (d+p)%(8*c)==0]
            print('c, admissible d',c,ds)
            if c==1:assert bool(ds)==(p==22547817889)
            if p==44952024049 and c==3:assert ds==[287]
            if (p==22547817889 and c==1) or (p==44952024049 and c==3):
                d=ds[-1]
                b=(2*p+c)//d
                verify(p,2,b,c,(p+d)//(8*c))

def bound_controls():
    cert(281)
    # c*n*j<4 after parity, reduced mod 5 and mod 6.
    for c,n,j in ((1,1,1),(3,1,1),(1,1,3)):
        assert all((16*a*a*c*n*j+4*a*(47*c*j-4*c*n*n-2209*n)-47**3-4*2209)%5
                   for a in range(5))
    assert all((12*t-140)%6 for t in range(6))
    for n,k in [(1,5),(2,2),(3,3),(4,2)]:
        assert 4*1101*n+47-4*n*n>0
        gap=(4*n*k-16)*1101+(47-4*n*n)*k-2209*n+4356
        assert gap>=0 and (gap==0)==(n==2)
    assert 2209*6>16*1100-4356 and 2209*12>16*1685-4356
    assert 4*1686>11098-4356
    for p,a,c,s in [(288285122419009,99751533,2,361255),(4577449,17339,6,11)]:
        cert(p)
        D=(p+47)//(4*a)
        assert D%6==0 and p%840==289 and p+47==4*a*D
        d=4*s*a*c-p
        b=(p*a+c)//d
        _,Q=verify(p,a,b,c,s)
        if d==47:
            assert 2209*D<16*a-4356
        else:
            t,n=(47*Q-1)//(4*a),(d-47)//(4*a)
            assert 47*t+n==a and n==2 and 2209*D==16*a-4356
            assert pow(p,15,31)==30 and p%23==5 and p%16==1
            assert all(pow(z,23,47)==1 for z in ff(a*D))
            cert((p+23)//24)
            assert all((4*h+1)%23 for h in divisors(((p+23)//4)**2))
        print('D, gap',D,2209*D-16*a+4356)
if __name__=='__main__':
    sign_controls()
    bound_controls()
