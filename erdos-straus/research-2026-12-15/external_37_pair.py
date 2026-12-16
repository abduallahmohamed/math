"""Exact split and nonsplit classification on two rows containing 37."""
from math import gcd
from closure_check import cert,ff,divs
from monotone_seed import step,check

def extend(S,a,d):
    return {v*pow(a,i,d)%d for v in S for i in (-1,0,1)}

def profiles(d,g,u):
    S={h*pow(g,-1,d)%d for h in divs(g*g)}
    assert (4*g*u)%d==1
    E=[v for v in range(1,d) if gcd(v,d)==1 and
       d-1 not in extend(extend(S,v,d),u*pow(v,-1,d)%d,d)]
    out=[]
    def search(xs,P,R,r):
        if d-1 in R:return
        if r==u:
            out.append(xs)
        for a in E[1:]:
            if xs and xs[-1]>a:continue
            if a*a%d==1 and xs.count(a)>=2:continue
            P2=P|{v*a%d for v in P}
            if P2.issubset(E):search(xs+(a,),P2,extend(R,a,d),r*a%d)
    search((),{1},S,1)
    print('d,g,u,E,profiles',d,g,u,E,out)
    return set(out)

def signature(d,z):
    xs=sorted(t%d for t in ff(z) if t%d!=1)
    if d==35:
        while xs.count(6)>=3:xs.remove(6);xs.remove(6)
    return tuple(xs)

if __name__=='__main__':
    F=profiles(35,333,18)
    G=profiles(55,518,3)
    for p,expected in [(3128645521,(False,False)),(26808621841,(False,True)),
                       (68248580401,(True,False)),(86008562641,(True,True))]:
        cert(p)
        assert p%(27720*13*6)==1 and p%1369==2
        A=(p+35)//1332
        B=(55*p+1)//2072
        assert 495*A-14*B==13 and (A%35,B%55)==(18,3)
        assert 333*A==(p+35)//4 and 518*B==(55*p+1)//4
        result=[]
        for d,g,z,table in [(35,333,A,F),(55,518,B,G)]:
            sig=signature(d,z)
            hs=[h for h in divs((g*z)**2) if (4*h+1)%d==0]
            assert bool(hs)==(sig not in table)
            result.append(bool(hs))
            if hs:
                h=hs[0]
                f,Q=d,(4*h+1)//d
                if d==55:f,Q=Q,f
                check(p,f,Q)
                r=ff(h)[0]
                assert step(p,(f+4*r,Q+4*r),r,1)==(f,Q)
            print('p,d,signature,hit',p,d,sig,bool(hs))
        assert tuple(result)==expected
