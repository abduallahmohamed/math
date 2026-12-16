"""Arithmetic checks for the two axis tests and the product-six formula.
Local, run with assertions enabled. No prime tuple assumption is tested here.
"""
from math import gcd, prod
from sympy import divisors, primerange, integer_nthroot
from shared13 import cert, ff
from monotone_seed import info, step, check


def row(p,a,c,f):
    assert f<p and f>0 and (p*a+c)%f==0 and (p+f)%(4*a*c)==0
    S=(p+f)//(4*a*c)
    Q,j=divmod(4*S*a*a+1,f)
    assert j==0 and info(p,f,Q)[2]==S*a*a
    return Q, S, check(p,f,Q)


def axes(p,n):
    out=[]
    for a,c in [(1,n),(n,1)]:
        F=ff(a*p+c)
        ds={1}
        for r in F:
            ds |= {r*x for x in ds}
        assert ds==set(divisors(a*p+c))
        for f in sorted(ds):
            if f<p and not (p+f)%(4*n):
                out.append((a,c,f))
    return out


def examples():
    for p,first in [(2549575941361,2),(4798081,5),(3850740210241,5),(1555129,7)]:
        cert(p)
        assert all(not axes(p,n) for n in range(1,first))
        a,c,f=axes(p,first)[0]
        Q,S,_=row(p,a,c,f)
        assert first**3<=p and (4*S)**3>=p*p
        print('first axis',p,first,(a,c,f),Q,S)
    p=1555129
    assert p%840==289
    f=23
    Q,S,xyz=row(p,3,2,f)
    assert (Q,S)==(101423,64798)
    start=(f+12,Q+12)
    assert info(p,*start)[3]!=0 and step(p,start,3,1)==(f,Q)
    print('mixed minimum',p,start,(f,Q),xyz)
    # No mixed product below six except the nonprimitive pair (2,2).
    # It reduces to (1,1) with the same f.
    assert all(a==1 or c==1 or gcd(a,c)>1 for a in range(1,6) for c in range(1,6//a+1) if a*c<6)
    p=1009
    cert(p)
    assert (2*p+3,3*p+2)==(43*47,13*233)
    row(p,2,3,47)
    for n in range(1, int(integer_nthroot(p,3)[0])+1):
        for _,_,f in axes(p,n):
            assert (2*p+3)%f and (3*p+2)%f
    assert (1,3,11) in axes(p,3)


def narrow():
    cert(263)
    for a,G in [(5081766147649,7983155260080),(102116456139889,231511502542320)]:
        # A subprogression within the 46 or 17 lift.
        x=a+G
        P=x+G**4*((87-x)*pow(G**4,-1,263)%263)
        T=263*G**4
        assert P%G==a and P%263==87 and P%23==14 and P%840==289
        assert P%24==1 and T%(24*263)==0
        assert gcd(T,P)==1
        for p in (P,P+T):
            Q,S,_=row(p,3,2,263)
            assert (4*S)**3>p*p
            if info(p,275,Q+12)[3]:
                assert step(p,(275,Q+12),3,1)==(263,Q)
        # Slope, constant of numerator, exact forced content.
        lines={(1,0,1),(1,23,24),(2,3,77),(23,1,312)}
        contents=[]
        for n in range(1,8):
            pair=[]
            for b,c in ((1,n),(n,1)):
                W=b*P+c
                h=gcd(W,T)
                pair.append(h)
                assert b*T%(4*n*h)==0
                for e in divisors(h):
                    assert (e+P)%(4*n) and (W//e+P)%(4*n)
                lines.add((b,c,h))
            contents.append(pair)
        assert contents[2]==[4,196] and contents[6]==[88,8]
        assert len(lines)==17
        for b,c,h in lines:
            assert (b*P+c)%h==0 and b*T%h==0
            assert gcd((b*P+c)//h,T)==1
            assert all(b*T//h%r==0 for r in primerange(2,24))
            assert all(b*d!=c*e for e,d,H in lines if (b,c,h)!=(e,d,H))
        print('lift',P%71,'primitive forms',len(lines),'contents',contents)


def simultaneous():
    for a,G in [(5081766147649,7983155260080),(102116456139889,231511502542320)]:
        P=a+G
        T=G**4
        lines={(1,0,1),(1,23,24),(2,3,77),(23,1,312)}
        count=0
        for b in range(1,19):
            for c in range(1,18//b+1):
                if gcd(b,c)!=1:
                    continue
                count+=1
                W=b*P+c
                h=gcd(W,T)
                assert b*T%(4*b*c*h)==0 and gcd(W//h,T)==1
                assert all((P+e)%(4*b*c) and (P+W//e)%(4*b*c) for e in divisors(h))
                lines.add((b,c,h))
        assert count==47 and len(lines)==50
        assert {(1,9,46),(18,1,7429),(3,2,1)}<=lines
        assert (P+9)//46%24==19 and (18*P+1)//7429%24==7
        for b,c,h in lines:
            assert (b*P+c)%h==0 and b*T%h==0
            assert gcd((b*P+c)//h,T)==1
            assert all(b*d!=c*e for e,d,H in lines if (b,c,h)!=(e,d,H))
        for r in primerange(2,51):
            assert any(all((b*T//h*j+(b*P+c)//h)%r for b,c,h in lines) for j in range(r))
        for k in range(10):
            x=a+k*G
            if x%25==4:
                b,c=(1,25) if x%71==46 else (25,1)
                row(x,b,c,71)
                assert G*10%(4*b*c*71)==0
            if x%25==9 and x%32==1:
                row(x,8,3,575)
                assert G*10%(96*575)==0
        print('joint lift',P%71,'pairs',count,'admissible forms',len(lines))


def semiprime():
    for p,u,v in [(3661366875264289,81294203,135115423),
                  (52886739035788849,11014169,14405101021)]:
        for k in (p,u,v):
            cert(k)
        assert u*v==3*p+2 and u**3>27*p and u<v
        assert all(d%24!=23 for w in (2*p+3,3*p+2) for d in divisors(w))
        assert p%25!=4 and (p%25!=9 or p%32!=1) and p%263!=87
        assert axes(p,1)
        print('mixed misses only',p,p%71,u,v)


def complements():
    cases=0
    for p in primerange(25,1500):
        if p%24!=1:
            continue
        first=axes(p,1)
        for a in range(1,19):
            for c in range(1,18//a+1):
                if gcd(a,c)>1:
                    continue
                W=a*p+c
                for f in divisors(W):
                    if f>=p or (p+f)%(4*a*c):
                        continue
                    g=W//f
                    assert g>a and 3*c<=a+g
                    if (p-1)%g==0:
                        assert c==1 and g==a+1 and a%4==3 and (p+1)%a==0 and first
                        cases+=1
                    if (p+1)%g==0:
                        assert a==c==1 and first
    assert row(433,7,1,379)[0]==15 and (1,1,7) in axes(433,1)
    assert not axes(73,1)
    print("complement controls, g dividing p-1",cases)


def subgroup():
    units=[1,5,7,11,13,17,19,23]
    for mask in range(256):
        d={r for i,r in enumerate(units) if mask>>i&1}
        H={1}
        for r in d:
            H|={x*r%24 for x in H}
        if 5 in H:
            assert (23 not in H)==(d<={1,5,7,11} or d<={1,5,13,17})
    print('mod 24 support masks',256)


def strip(L):
    # Small controls for the proof valid for every fixed L.
    B=max(23,2*L+1)
    P,T=0,1
    for r in primerange(2,B+1):
        v=r
        while v<=16*(L+1)**2:
            v*=r
        t=1 if r!=23 else -2*pow(3,-1,v)%v
        P+=T*((t-P)*pow(T,-1,v)%v)
        T*=v
    assert P%840==1 and P%23==7
    for n in range(1,L+1):
        for b,c in [(1,n),(n,1)]:
            W=b*P+c
            h=gcd(W,T)
            assert gcd(W//h,T)==1 and b*T%(4*n*h)==0
            for r in primerange(2,B+1):
                assert (b*T//h)%r==0
            for e in divisors(h):
                assert (e+P)%(4*n) and (W//e+P)%(4*n)
    row(P+T,3,2,23)
    print('strip control L',L,'forms',2*L)


if __name__=='__main__':
    examples()
    narrow()
    simultaneous()
    subgroup()
    semiprime()
    complements()
    strip(23)
    strip(64)
