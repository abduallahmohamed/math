"""Replay both the grid separation and the prime-transfer equality cases."""
from collections import Counter
from math import gcd
from pathlib import Path
from shared13 import cert, ff
from least43gap import info, step, check

def hit(q,W):
    S={1}
    for r in ff(W):
        S={x*pow(r,i,q)%q for x in S for i in range(3)}
    return int(-pow(4,-1,q)%q in S)

def profile(p):
    cert(p)
    assert p%2453760 in (676921,1767481)
    neg=[r for r in ff((p*71+1)//4) if pow(r,35,71)==70]
    rows={q:(hit(q,(p+q)//4),hit(q,(p*q+1)//4)) for q in [3,39,71,135,223,791]}
    print(p,'N,M hits',rows,'negative at M71',neg)
    return rows,neg

def replay(p,f,Q,s,a,c):
    b=Q*c-a
    assert gcd(a,b)==gcd(a,c)==gcd(b,c)==1
    assert f==4*s*a*c-p and Q%284==223 and 4*s*a*b==p*Q+1
    assert check(p,f,Q)==(s*a*c,s*b*c,p*s*a*b)
    assert pow(s,p//2,p)==p-1
    if s%71:
        if b%71==0:a,b=b,a
        assert a%71==0 and b%71==10*c%71
        ell=min(r for r in ff(s) if pow(r,p//2,p)==p-1)
        assert 53960*ell<=1359*p+1
        assert step(p,(f+4*ell,Q+4*ell),ell,1)==(f,Q)

def enumerate_small(p):
    count=0
    for f in range(135,p,284):
        B=(p+f)//284
        D=[1]
        for r,e in Counter(ff(B)).items():
            D=[d*r**j for d in D for j in range(2*e+1)]
        count+=len(D)
        assert all((284*h+1)%f for h in D)
    print('direct stripped candidates',count)
    assert count==1008380

if __name__=='__main__':
    P=5584441
    out={P:[[],[],[]],50842681:[[],[],[]],71835961:[[],[],[]]}
    ends=set()
    for line in Path('grid71.log').read_text().splitlines():
        p,i,n,f,Q,s,a,c=map(int,line.split())
        assert (p,i) not in ends
        if not f:
            ends.add((p,i))
            continue
        assert f<p and i==(0 if s%71==0 else 1 if a%71==0 else 2)
        replay(p,f,Q,s,a,c)
        out[p][i].append(c)
    assert len(ends)==9
    assert out[P]==[[],[115],[]]
    assert out[50842681][0]==[3] and sorted(out[71835961][0])==[2,2,5,14,55,511]
    for p,L in out.items():
        rows,neg=profile(p)
        assert rows[71]==(0,0) and not rows[135][0] and bool(neg)==(p!=P)
        print('c by case',L)
    enumerate_small(P)
    f,Q=419,74063
    N,M,H,e,_=info(P,f,Q)
    assert H//71==109269 and (N//71)**2%(H//71)!=0
    start=f+284,Q+284
    assert step(P,start,71,1)==(f,Q) and info(P,*start)[3]==3566401
    x,y,z=check(P,f,Q)
    assert gcd(M*M//H,71)==1
    print('unique',N,M,H,e,'denominators',x,y,z,'swap f',4*y-P)
    assert all(c*(10*c%71)>=20 for c in range(2,20))
    assert [u for u in range(1,241) if u%40==19 and (71*u+10)%16==15 and u%3==1]==[19]
    assert (4*16*71*19**2+1)%135==0
    for u,p in [(19,834955321),(19,1135404601),(259,1413479309881),(259,2266846599481)]:
        rows,neg=profile(p)
        t=71*u
        Q=t+10
        s,r=divmod(p*Q+1,40*t)
        assert not r
        cert(s)
        assert s!=71
        f=4*s*t-p
        replay(p,f,Q,s,t,1)
        assert (10*p+1)%(71*u)==0 and u%40==19
        if u==259:
            assert neg and rows[71]==(0,0) and not rows[135][0]
            assert 735560*s==18399*p+1
        else:
            assert rows[135][0] and 53960*s==1359*p+1
        print('equality',p,s,f,Q)

    from sympy import divisors
    from fractions import Fraction as F
    assert [(b,c) for c in range(2,121) for b in range(1,120//c+1)
            if (b-10*c)%71==0 and gcd(b,c)==1]==[(9,8),(8,15),(2,57),(1,64)]
    assert max(F(1,i)+F(1,j) for i,j in [(142,121),(8*1775,72),(71,1004),(426,81),(142,152)])<F(1,65)
    for p,expected in [(P,[]),(71835961,[]),(44844601,[(10,1,559)]),
                       (1102415161,[(10,1,319),(1,64,199)])]:
        rows,_=profile(p)
        assert not rows[223][1] and not rows[791][1]
        result=[]
        for b,c in [(10,1),(1,64)]:
            for r in divisors((p*b+c)//71):
                if (p+r)%(4*b*c):continue
                t=(p*b+c)//r
                s=(p+r)//(4*b*c)
                assert t%71==0 and 256*s>p and (t+b)%c==0
                Q=(t+b)//c
                f=4*s*t*c-p
                replay(p,f,Q,s,t,c)
                assert 4*s*b*c-p==r and step(p,(f+284,Q+284),71,1)==(f,Q)
                result.append((b,c,r))
        print('large cases',p,result)
        assert result==expected
    p=712267321
    rows,neg=profile(p)
    assert rows[71]==(0,0) and neg and not rows[135][0]
    indices=[]
    for line in Path('grid71_strip.log').read_text().splitlines():
        z,i,n,f,Q,s,a,c=map(int,line.split())
        assert (z,i)==(p,0)
        if not f:continue
        replay(p,f,Q,s,a,c)
        j,f0=divmod(f,284*a*c)
        indices.append(j)
        if j:
            assert [(a*p+c)%(f0+h*284*a*c) for h in range(j+1)]==[328064,656964,0]
    assert sorted(indices)==[0,0,0,0,2]
    print('stripped lifts',indices)
