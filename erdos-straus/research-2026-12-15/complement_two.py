"""Replay locally with nice -n 10 python3 complement_two.py.
Each enumeration here checks a stated algebraic implication on finite controls.
"""
from collections import Counter
from math import gcd
from sympy import divisors, primerange
from sympy.ntheory.modular import crt
from cube_axes import cert, ff, row, info, step

LIFTS = [(5081766147649,7983155260080,5695012414891497889),
         (102116456139889,231511502542320,42604237883309120209)]


def hits(p,a,c):
    W=a*p+c
    ds={1}
    for l in ff(W):
        ds |= {l*d for d in ds}
    assert ds==set(divisors(W))
    return sorted(d for d in ds if d<p and (p+d)%(4*a*c)==0)


def check_two(p,a,c,f,Q,g,early):
    for s in (2,-2):
        if (p-s)%g:
            continue
        j,r=divmod(s*a+c,g)
        assert not r
        if j==0:
            assert (s,a,c)==(-2,1,2)
        elif j==-1:
            assert s==-2 and c in (1,3) and c*g in early[1,2]
        elif j==2:
            assert s==2 and c==4 and (p+2)//a in early[1,2]
        elif j==1 and c==3:
            assert s==2 and a//2 in early[1,1]
        else:
            assert (s,j,c)==(2,1,1)
            assert a%24==2 and (p+1)%a==0 and g==2*a+1 and Q==3*a+1
            assert ((p+1)//a+6)%g==0 and ((p+1)//a+6)//g%12==11
            assert p+1>=22*a*a+5*a
        yield (s,j,c)


def exhaustive():
    # Recover normalized primitive pairs independently from H|N².
    counts=Counter()
    branches=Counter()
    reductions=Counter()
    for p in primerange(73,1600):
        if p%24!=1:
            continue
        cert(p)
        early={(1,c):hits(p,1,c) for c in (1,2)}
        seen=set()
        for f in range(3,p,4):
            n=(p+f)//4
            for H in divisors(n*n):
                Q,r=divmod(4*H+1,f)
                if r:
                    continue
                b=gcd(n,H)
                a,c=H//b,n//b
                g=(a*p+c)//f
                assert row(p,a,c,f)[0]==Q and g==c*Q-a and g>a
                counts.update(check_two(p,a,c,f,Q,g,early))
                if c==1 and (p-2)%g==0 and g==2*a+1:
                    seen.add(a)
                if a>1 and (p-1)%a==0:
                    if f==a-1:
                        row(p,1,c,f)
                        reductions['f']+=1
                    elif Q==a-1:
                        assert row(p,1,c-1,(p+c-1)//g)[0]==Q
                        reductions['Q']+=1
                    elif not early[1,2]:
                        assert p-1>a*(8*a-10)
                        reductions['bound']+=1
                if (p+1)%a or early[1,1]:
                    continue
                w,h=(f-1)//a,(Q-1)//a
                k=(w+h)//a
                assert f==a*w+1 and Q==a*h+1 and w+h==k*a
                assert (p+1)//a==(c*h-1)*w+c*k
                assert p+1>=a*(16*a+2)
                branches['odd' if a%2 else 'even']+=1
        assert seen=={a for a in divisors(p+1) if a%24==2 and (p-2)%(2*a+1)==0}
    for p,a,c,f in [(6481,14,3,2927),(2473,5,4,1767)]:
        cert(p)
        Q=row(p,a,c,f)[0]
        early={(1,v):hits(p,1,v) for v in (1,2)}
        counts.update(check_two(p,a,c,f,Q,c*Q-a,early))
    assert len(counts)==6
    print("reductions and minus bound",dict(reductions))
    cert(409)
    assert not hits(409,1,1) and 409+1==5*(16*5+2)
    assert row(409,5,1,11)[0]==191 and row(409,5,1,31)[0]==71
    print('small controls (s,j,c)',sorted(counts.items()),'size bound',dict(branches))


def lifts():
    for base,G,p in LIFTS:
        cert(p)
        assert (p-base)%G==0 and p%37==36 and p%149==2
        assert p%263!=87 and p%25!=4 and (p%25!=9 or p%32!=1)
        assert not any(hits(p,a,c) for a,c in [(1,1),(1,2),(2,1)])
        assert hits(p,1,3)
        f=(74*p+1)//149
        Q,S,xyz=row(p,74,1,f)
        assert Q==223 and 74**3<=p
        start=(f+8,Q+8)
        assert info(p,*start)[3]!=0 and step(p,start,2,1)==(f,Q)
        print('lift',p%71,'p',p,'f',f,'Q',Q,'A3',hits(p,1,3)[0])
        # Both outcomes of the complement test on 47-pair local models.
        for win in (False,True):
            z=4
            mods=[G**4,263**2]
            residues=[base+z*G,1]
            if win:
                mods.extend([37**2,149**2])
                residues.extend([36,2])
            P,T=map(int,crt(mods,residues))
            assert P%25==19 and P%263==1
            forms={(1,0,1),(1,23,24),(2,3,77),(23,1,312)}
            count=0
            for a in range(1,19):
                for c in range(1,18//a+1):
                    if gcd(a,c)!=1:
                        continue
                    W=a*P+c
                    h=gcd(W,T)
                    count+=1
                    assert a*T%(4*a*c*h)==0
                    assert all((P+e)%(4*a*c) and (P+W//e)%(4*a*c) for e in divisors(h))
                    forms.add((a,c,h))
            assert count==47 and len(forms)==50
            assert gcd(P+1,T)==170*(37 if win else 1)
            for a,c,h in forms:
                assert (a*P+c)%h==0 and a*T%h==0
                assert gcd((a*P+c)//h,T)==1
                assert all(a*d!=b*c for b,d,k in forms if (a,c,h)!=(b,d,k))
            for l in primerange(2,51):
                assert any(all(((a*P+c)//h+j*(a*T//h))%l for a,c,h in forms) for j in range(l))
            if win:
                assert row(P,74,1,(74*P+1)//149)[0]==223
            print('model',P%71,'content at 1',gcd(P+1,T),'forms',len(forms))


def multiplicity():
    P,T=map(int,crt([840,11**4,23**2],[1,11**3-1,23-2]))
    p=P+990*T
    assert p==6446430998281
    for v in (p,(p+1)//(2*11**3),(p+2)//(3*23),(2*p+1)//3):
        cert(v)
    for a,c,m in [(1,1,4),(1,2,2),(2,1,0)]:
        ds=hits(p,a,c)
        assert len(ds)==m
        for f in ds:
            row(p,a,c,f)
        print('multiplicity',p,a,c,ds)
    cert(241)
    assert hits(241,1,1)==[11]


def minimum():
    p=55321322281
    cert(p)
    assert p%840==1 and p%9==7 and 20**3<=p
    assert any(int(s.split()[0])==p for s in open('big.check'))
    for n in range(1,21):
        rows=[(a,n//a,f) for a in divisors(n) if gcd(a,n//a)==1 for f in hits(p,a,n//a)]
        restricted=[v for v in rows if (p-1)%v[0]==0 or (p+1)%v[0]==0]
        if n<9:
            assert not rows
        if n==9:
            assert rows==[(9,1,227)]
            assert row(p,*rows[0])[0]==2193356399
            print("minimum",p,n,rows)
        if n<20:
            assert not restricted
        else:
            assert restricted==[(1,20,f) for f in (999,98679,2354199,11772999)]
            for v in restricted:
                row(p,*v)
            print("restricted minimum",p,n,restricted)


if __name__=='__main__':
    exhaustive()
    lifts()
    multiplicity()
    minimum()
