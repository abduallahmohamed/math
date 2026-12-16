"""Pointwise checks for the failed prime transfer and the Q=11 gap criterion."""
from collections import Counter
from math import gcd, isqrt, prod
from itertools import product
from prefix_exit import cert, check, divs, ff, info, targets, upper


def gap_rows(p,q):
    m=(p*q+1)//4
    rows=[]
    for s in divs(m):
        if len(ff(s))!=len(set(ff(s))):
            continue
        for b in divs(m//s):
            big=m//(s*b)
            if b>=big or (b+big)%q:
                continue
            f,rem=divmod(4*s*b*b+1,q)
            assert not rem and f<p
            check(p,f,q)
            assert (big-b>q)==(f+4*s*b<p)
            rows.append((s,b,big))
    return sorted(rows)


def retention():
    p=20521
    cert(p)
    rows=[]
    for f,q in targets(p):
        if f>=p:
            continue
        n,m,h,_,g=info(p,f,q)
        s=prod(r for r,e in Counter(ff(h)).items() if e%2)
        b=isqrt(h//s)
        B=m//(s*b)
        assert s*b*b==h and (B-b>q)==(f+4*s*b<p)
        rows.append((q,f,s,b,B,gcd(h,5213),gcd(g*g//h,5213)))
    retained=sorted(t for t in rows if t[-2]!=1)
    assert retained==[(63,331,5213,1,62,5213,5213),(791,18687,26,377,414,13,13)]
    gaps=sorted((q,f) for q,f,s,b,B,_,_ in rows if B-b>q)
    assert len(rows)==14 and gaps==[(95,11),(335,23),(551,535),(659,39),(1191,23),(1895,87)]
    # Independent check restricting H=r*k, k|r*u². A larger orientation is not counted.
    for r in (13,401):
        found=[]
        for u in range(p//(4*r)+1,p//(2*r)+1):
            f=4*r*u-p
            for k in divs(r*u*u):
                q,rem=divmod(4*r*k+1,f)
                if not rem:
                    found.append((q,f))
        assert sorted(found)==sorted(t[:2] for t in rows if t[5]%r==0)
    print('p=20521 retained (Q,f,s,b,B,shared,strong)',retained)
    print('gap exits (Q,f)',gaps)


def classification(p):
    cert(p)
    M=(11*p+1)//4
    factors=ff(M)
    assert p%24==1 and M%2 and M%3==0
    # Squarefree normalized enumeration, and independent signed-support enumeration.
    pairs=gap_rows(p,11)
    residues={1}
    for r in factors:
        residues={a*pow(r,e,11)%11 for e in (-1,0,1) for a in residues}
    assert bool(pairs)==(10 in residues)
    defect=[r for r in factors if r%11 in (2,6,7,8,10)]
    profile=sorted(r%11 for r in factors if r%11!=1)
    miss=not defect or profile==[2,3,6]
    tight=False
    for r in set(defect):
        if M%(3*r*r):continue
        t=M//(3*r*r)
        if t<=3 or len(ff(t))!=1:continue
        tight |= (r%11==2 and t%11==3 and r==3*t+4)
        tight |= (r%11==6 and t%11==4 and t==3*r+8)
    gap=any(B-b>11 for s,b,B in pairs)
    assert miss==(not pairs) and tight==(bool(pairs) and not gap)
    print('p',p,'M11',factors,'pairs',pairs,'gap',gap)
    return pairs


def no_direct_profiles():
    # All nonidentity subset supports with no log 5. Count vectors are bounded
    # by the proof in the checkpoint. The distinguished log 8 represents 3.
    profiles=set()
    for n1,n9,n2,n8 in product(range(3),range(3),range(5),range(5)):
        if not n1+n9:continue
        L=[1]*n1+[9]*n9+[2]*n2+[8]*n8
        if sum(L)%10:continue
        D={0}
        for v in L+[8]:D|={(x+v)%10 for x in D}
        if 5 in D:continue
        profiles.add(tuple(sorted(L+[8])))
    assert profiles=={(1,8,9),(1,1,8,9,9),(1,1,8,8),(2,8,9,9)}
    print('nonidentity profiles with negatives and no direct divisor',sorted(profiles))


def fixed_sides(p):
    cert(p)
    out=[]
    for q in [3,7,11,15,19,23]:
        N,M=(p+q)//4,(p*q+1)//4
        nhit=any((4*h+1)%q==0 for h in divs(N*N))
        mhit=bool(gap_rows(p,q))
        if q in (3,7,11,23):
            for w,hit in ((N,nhit),(M,mhit)):
                neg=[r for r in ff(w) if pow(r,q//2,q)==q-1]
                if q in (3,7):
                    assert bool(neg)==hit
                    if q==7 and w==M and hit:
                        assert any(t%7==6 and t>8 for t in divs(M))
                else:
                    x,y=(2,6) if q==11 else (5,14)
                    profile=sorted(r%q for r in ff(w//((q+1)//4)) if r%q!=1)
                    allowed=([x,y],) if w==M else ([x],[y],[x,y])
                    assert (not hit)==(not neg or profile in allowed)
        out.append((q,nhit,mhit))
    print('p',p,'(q,N hit,M hit)',out)
    return out


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    retention()
    no_direct_profiles()
    assert not classification(12841)
    assert classification(3361)==[(13,9,79),(79,9,13)]
    assert classification(57152617)==[(541,537,541)]
    assert classification(15184860001)==[(1667,5001,5009)]
    assert fixed_sides(15184860001)[0:3]==[(3,True,False),(7,True,False),(11,True,True)]
    for p in (73,97,241,1129,12841,20521,57152617):
        fixed_sides(p)
    for p,first in ((973561,23),(48152161,19)):
        assert not upper(p)
        rows=fixed_sides(p)
        assert [q for q,n,m in rows if n or m]==[first]
        assert all(v%4!=3 for v in divs(p+1))
        assert all(v%8!=7 for w in [p+2,2*p+1] for v in divs(w))
    assert ff((48152161+11)//4)==[3,4012681]
    assert ff((48152161+23)//4)==[2,3,2006341]
    p=8498755153516906321
    r=1374511
    assert p==(12*r*r*(3*r+8)-1)//11
    assert classification(p)==[(r,3*r,3*r+8)]
    assert fixed_sides(p)[:2]==[(3,False,False),(7,False,False)]
    assert (p+1)%11==0
    assert {(4*u*u*(u-4)-1)%5 for u in (1,2,3)}=={2,3}
    for p in (57152617,15184860001,8498755153516906321):
        for s,b,B in gap_rows(p,11):
            f=(4*s*b*b+1)//11
            n=(p+f)//4
            x=f+(4 if n%2 else 8)*s
            assert x<p and x%8==7 and n%s==0
            print('Q11 tight case grid',p,'f',f,'x',x,'prime',s)
