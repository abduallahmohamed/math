"""Local checks for the partial-factor estimates. Run with assertions on."""
from collections import Counter
from math import gcd, isqrt
from sympy import divisors, primerange
from complement_two import hits, row, cert, ff


def small_plus():
    for u,k in [(5,4),(10,3),(26,3)]:
        possibilities=[]
        for w in range(1,k*u):
            h=k*u-w
            if u*w%4!=2 or u*h%4!=2:
                continue
            Z=w*h+k
            for b in range(2,isqrt(Z//8)+1):
                if Z%(4*b*b):
                    continue
                t=Z//b-w
                if t>w and u*t%24==2 and gcd(t,b)==1:
                    possibilities.append((b,t,w,h))
        assert not possibilities
        print('small plus, c=1 and b>=2',u,k,possibilities)


def split(p,a,c,f,s):
    Q,S,_=row(p,a,c,f)
    u=gcd(a,p+s)
    b=a//u
    t=(p+s)//u
    w,h=(f-s)//u,(Q-s)//u
    k=(w+h)//u
    assert (f,Q)==(u*w+s,u*h+s) and w+h==k*u
    assert 4*S*b*b==w*h+s*k and t==4*S*b*c-w and gcd(b,t)==1
    assert k*f==4*S*b*b+w*w and k*Q==4*S*b*b+h*h
    assert k*p+w*w==4*S*b*(k*u*c-b)
    assert h*h*p+k==4*S*b*(k*u*(c*Q-a)-b*p)
    return u,b,t,w,h,k,S,Q


def control():
    counts=Counter()
    failed=[]
    for p in primerange(73,1600):
        if p%24!=1:
            continue
        cert(p)
        rows=[]
        for f in range(3,p,4):
            n=(p+f)//4
            for H in divisors(n*n):
                if (4*H+1)%f:
                    continue
                D=gcd(H,n)
                a,c=H//D,n//D
                rows.append((a*c,a,c,f))
        minimum=min(rows)[0]
        for rank,a,c,f in rows:
            for s in (-1,1):
                if gcd(a,p+s)==1:
                    continue
                u,b,t,w,h,k,S,Q=split(p,a,c,f,s)
                if t<8*u-10:
                    failed.append((p,a,c,f,s))
                if rank==minimum:
                    counts[s]+=1
                    assert b*t>8*u-10 if s==-1 else b*t>=16*u+2
                    if b<=4:
                        assert t>=8*u-10
                    if s==-1:
                        assert not (w<u and S*u%w==0)
                        assert not (h<u and S*u%h==0)
                if s==-1 and w<u and S*u%w==0:
                    D=gcd(b,c*w)
                    row(p,b//D,c*w//D,f)
                    counts['w']+=1
                if s==-1 and h<u and S*u%h==0:
                    cc=c*h-b
                    g=c*Q-a
                    F,r=divmod(b*p+cc,h*g)
                    D=gcd(b,cc)
                    assert not r and row(p,b//D,cc//D,F)[0]==Q
                    counts['h']+=1
    assert failed==[(313,8,1,167,-1),(601,14,1,15,1)]
    print('minimum sign checks and reductions',dict(counts),'nonminimum failures',failed)
    assert split(55321322281,9,1,227,-1)[:2]==(3,3)


def rigid():
    # For fixed Q, every possible H divides M^2. For fixed f use N^2.
    for p,a,f,s in [(2857,147,83,-1),(5359609,63871,5555,1)]:
        cert(p)
        u,b,t,w,h,k,S,Q=split(p,a,1,f,s)
        assert t<8*u-10
        assert not hits(p,1,1) and not hits(p,1,2) and hits(p,2,1)
        for W,label,other in [((p+f)//4,f,Q),((p*Q+1)//4,Q,f)]:
            ff(W)
            possible=[(4*H+1)//label for H in divisors(W*W)
                      if (4*H+1)%label==0 and (label==f or (4*H+1)//label<p)]
            assert possible==[other]
        d=gcd(k,w*w)
        new=hits(p,k//d,w*w//d)
        assert bool(new)==(s==1)
        print('rigid',p,a,f,Q,'u,b,t,w,h,k,S',u,b,t,w,h,k,S,'transfer',new)
    for p,a,f in [(409,5,11),(17977,909,203),(5359609,63871,5555)]:
        cert(p)
        u,b,t,w,h,k,S,Q=split(p,a,1,f,1)
        assert (w,k)==(2,8) and S*b*b==4*u+1
        F=(2*p+1)//S
        assert F==b*(8*u-b) and F in hits(p,2,1)
        row(p,2,1,F)
        print('product two',p,F)


def label_model():
    from complement_two import LIFTS, crt
    for base,G,_ in LIFTS:
        P,T=map(int,crt([G**4,263**2],[base+4*G,1]))
        forms={(1,0,1),(1,23,24),(2,3,77),(23,1,312)}
        forms|={(a,c,gcd(a*P+c,T)) for a in range(1,19)
                for c in range(1,18//a+1) if gcd(a,c)==1}
        assert len(forms)==50 and gcd(T,P+1)==170
        table=[]
        for d in divisors(85):
            q=2*d+1
            contents=[]
            for a,c in [(1,q),(q,1)]:
                h=gcd((a*P+c)//4,T)
                assert a*T%(4*h*q)==0
                V=(a*P+c)//(4*h)
                assert all((4*e*V**i+1)%q for e in divisors(h*h) for i in range(3))
                forms.add((a,c,4*h))
                contents.append(h)
            h=gcd((P+85//d)//2,T)
            assert h%2==1 and T%(2*h)==0
            forms.add((1,85//d,2*h))
            table.append((d,*contents,h))
            for C,J in [(d*((85//d+1)//2),0),(d*h,2)]:
                for e in divisors(C*C):
                    for i in range(3):
                        for j in range(J+1):
                            assert 4*e*(-1)**(i+j)+(2*d)**i*(2*h)**j!=0
        assert len(forms)==55
        for a,c,H in forms:
            assert (a*P+c)%H==a*T%H==0
            assert gcd((a*P+c)//H,T)==1
            assert all(a*v!=c*u for u,v,D in forms if (a,c,H)!=(u,v,D))
        for l in primerange(2,56):
            assert any(all(((a*P+c)//H+j*(a*T//H))%l for a,c,H in forms)
                       for j in range(l))
        print('lift',P%71,'admissible forms',len(forms),'d,N,M,h',table)


def large_factor():
    from complement_two import LIFTS, info, step
    for (base,G,_),j,f in zip(LIFTS,[8,16],[83,1392311]):
        p=base+j*G
        R=(p+1)//170
        cert(p)
        cert(R)
        assert p==170*R-1 and R>85**2 and not hits(p,1,1)
        Q,S,_=row(p,1,3,f)
        N,M,H,E,_=info(p,f,Q)
        assert N%R and M%R and not E
        r=ff(S)[0]
        start=(f+4*r,Q+4*r)
        assert info(p,*start)[3] and step(p,start,r,1)==(f,Q)
        print('large factor',p,R,p%71,f,Q,r)
    # Below the threshold, or with a 3 mod 4 divisor of B.
    cert(409)
    assert not hits(409,1,1) and info(409,11,23)[3]==0 and (409+11)//4%5==0
    p,R=937,67
    cert(p)
    cert(R)
    Q=2*R+1
    N,M,H,E,_=info(p,7,Q)
    assert p==14*R-1 and R>49 and not E and H==N and M%R==0
    print('L=0 control',p,R,7,Q)


def neighbors():
    from complement_two import LIFTS, crt
    for (base,G,_),z,R in zip(LIFTS,(7,5),(405570636637,22390002922453)):
        p=170*R-1
        for sign in (1,-1):
            ff(R-sign)
            found=[]
            for f in divisors(R-sign):
                if f%4!=3:
                    continue
                for n in divisors((p+f)//4):
                    for a,c in ((1,n),(n,1)):
                        if (a*p+c)%f==0:
                            row(p,a,c,f)
                            found.append((n,f,a,c))
            assert bool(found)==(sign==1)
            print("real neighbor",p,sign,len(found),sorted(found)[:1])
        P,T=map(int,crt([G**4,263**2],[base+z*G,1]))
        assert gcd(P+1,T)==170
        forms={(1,0,1),(1,23,24),(2,3,77),(23,1,312)}
        for sign,h in [(1,132),(-1,2)]:
            assert gcd((P+1)//170-sign,T)==h
            forms.add((1,1-170*sign,170*h))
            for e in divisors(h):
                if e%2:
                    ell=170*h//e
                    A=170*sign-1
                    assert A>0 or (ell+1)%abs(A)
        for a in range(1,19):
            for c in range(1,18//a+1):
                if gcd(a,c)!=1:
                    continue
                W=a*P+c
                h=gcd(W,T)
                assert a*T%(4*a*c*h)==0
                assert all((P+e)%(4*a*c) and (P+W//e)%(4*a*c) for e in divisors(h))
                forms.add((a,c,h))
        for q in (3,11,35,171):
            for a,c in [(1,q),(q,1)]:
                h=gcd((a*P+c)//4,T)
                assert a*T%(4*h*q)==0
                V=(a*P+c)//(4*h)
                assert all((4*e*V**i+1)%q for e in divisors(h*h) for i in range(3))
                forms.add((a,c,4*h))
        assert len(forms)==55
        for a,c,H in forms:
            assert (a*P+c)%H==a*T%H==0
            assert gcd((a*P+c)//H,T)==1
            assert all(a*v!=c*u for u,v,D in forms if (a,c,H)!=(u,v,D))
        for l in primerange(2,56):
            assert any(all(((a*P+c)//H+j*(a*T//H))%l for a,c,H in forms)
                       for j in range(l))
        print('neighbor model',P%71,z,len(forms))


if __name__=='__main__':
    small_plus()
    control()
    rigid()
    label_model()
    large_factor()
    neighbors()
