"""Finite classes forced by an exit using two previous factors."""
from math import gcd,lcm
from itertools import combinations_with_replacement
from inherited_pair import divs

def classes(K):
    for q,r in combinations_with_replacement(range(11,K+1,4),2):
        for L in range(3,q,4):
            for i in divs((q-L)//4):
                z=(q-L)//(4*i)
                if z==1:continue
                for j in divs((r-L)//4):
                    w=(r-L)//(4*j)
                    if w==1:continue
                    f,a=divmod(4*z*w+1,L)
                    if a or f<=K:continue
                    x,y=w+f*i,z+f*j
                    Q=q+4*x*j
                    if Q<=K:continue
                    W=4*lcm(x,y)
                    for side,F in [('M',f),('N',Q)]:
                        if gcd(F,W)!=1 or (F+1)%gcd(W,24):continue
                        p=next(v for v in range(-F,-F+24*W,W) if v%24==1)
                        T=lcm(24,W)
                        p=p%T
                        yield side,p,T,(q,r,f,Q,x,y)

def forced(p,T,K):
    for a in range(3,K+1,4):
        for name,w,step in [('N',(p+a)//4,T//4),('M',(p*a+1)//4,T*a//4)]:
            D=gcd(w,step)
            for h in divs(D*D):
                if (4*h+1)%a==0:return a,name,h
    return None
if __name__=='__main__':
    from inherited_pair import cert,check,miss,build
    p=6541736041
    cert(p)
    assert all(miss(p,q) and all((4*h+1)%q for h in divs(((p+q)//4)**2)) for q in range(3,52,4))
    assert not any(list(build(p,q,r)) for q,r in combinations_with_replacement(range(3,52,4),2))
    C=list(classes(51))
    assert len(C)==6
    for side,a,T,(q,r,f,Q,x,y) in C:
        if side=='N':f,Q=Q,f
        assert (a+f)%(4*lcm(x,y))==0 and f*Q==4*x*y+1
        assert a%24==1 and T%24==0 and T%(4*lcm(x,y))==0
        assert p%T!=a
        print(side,a,T,q,r,f,Q,x,y,forced(a,T,51),p%T)
    print('prefix failure and first hit',p,check(p,111,55))
