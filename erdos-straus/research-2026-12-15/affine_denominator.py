"""Tests of the affine prime exclusion for four-row controls. Not a proof of existence."""
from offset_cert import *
from shared_profiles import reach

def test(p,u,v,r):
    h,t=divmod(u*p+v,r)
    cert(p);cert(r)
    assert not t and r>(u+v)**3*h*h
    if u==5 and v==1:
        assert all((d+p)%20 for d in divs(5*p+1))
    elif u==1 and v in (11,23):
        n=(p+v)//4
        assert all((4*d+1)%v for d in divs(n*n))
        assert v-1 not in reach(v,ff(n))
    else:raise ValueError
    print('excluded p u v r h',p,u,v,r,h)

def scan():
    for p in [143271361,1850657041,179156881,200833921]:
        test(p,5,1,(5*p+1)//66)
    p=9264103016401
    for v in [11,23]:
        test(p,1,v,(p+v)//(v+1))
    for p in [73,97,193]:
        out=[]
        for f,Q in targets(p):
            H=(f*Q-1)//4;N=(p+f)//4;Y=N*N//H
            d=f*f-16*Y
            if d>=0 and isqrt(d)**2==d:
                v,w=(f-isqrt(d))//2,(f+isqrt(d))//2
                assert (p*p-v*v)%f==0 and v*w==4*Y
                out.append((f,Q,v,w))
        assert bool(out)==(p!=193)
        print('square controls',p,out)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    scan()
