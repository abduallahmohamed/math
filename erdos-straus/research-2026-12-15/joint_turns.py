"""Controls for turn counts, cap obstructions, and unit-factor criteria."""
from math import isqrt,gcd,prod
from fractions import Fraction as F
from joint_control import state,least,ff,ds,cert
from sympy import primerange

def grid(p,f,where,r):
    assert state(p,f,*where)[0]%r==0

def segment(p,f,a,b,r,t):
    grid(p,f,a,r);grid(p,f,b,r)
    assert b[1]-a[1]==t*(b[0]-a[0]) and (b[0]-a[0])%(f*r)==0
    return max(*a,*b)

def runs(p,d,q):
    g,e,_=state(p,4,d,q)
    assert not e and g>1
    for a in [(2*d-q,2*d-q),(q-d+7,2*(q-d)+7)]:
        if min(a)>0 and state(p,4,*a)[0]>1:return 2
    r=min(ff(g));assert r>2
    b=0
    while (2*d-q+4*r*b)<7 or (2*d-q+4*r*b)%8!=7:b+=1
    w=4*r*b
    T=2*d-q+w
    X=d+w,q+w
    Y=X if (p+X[0])%8==0 else (X[0]+4*r,X[1]+8*r)
    for a,z,s,t in [((7,7),(T,T),2,1),((T,T),Y,2,2),(Y,X,r,2),(X,(d,q),r,1)]:
        segment(p,4,a,z,s,t)
    return 3

def turn_controls():
    p=433;cert(p)
    assert runs(p,167,3)==runs(p,1127,3)==3 and runs(p,7,63)==2
    resultants=[]
    for a in [5,13]:
        K=6*a*6-65
        resultants.append((520-K)**2-9*K*K)
        d=4*a*6*5-p;z=2*d-3
        assert 3*((p+z)//4)==K*5-2
        assert state(p,4,z,z)[0]==1
    R=abs(prod(resultants))
    assert gcd(6240*R,p)==1
    print('three-run row resultants',resultants)
    for t in [1,2]:
        delta=t*403-55
        assert (delta**2+4*t)%17==0
    assert state(17,4,403,55)[0]==3 and pow(3,8,17)==16
    print('double singular example',17,403,55)
    # Complete unrestricted split-line search. Any hit on a split positive-slope
    # integral line has Q>=d and hence d<=p. No assumption on the slope.
    p=2521;cert(p)
    hits=[]
    for d in range(3,p,4):
        for h in ds(ff((p+d)//4)*2):
            q,j=divmod(4*h+1,d)
            if not j:
                assert not state(p,4,d,q)[1]
                hits.append((d,q))
                assert not any(x>1 and x%d==1 for x in ds(ff(4*h)))
    assert len(hits)==6
    print('p=2521 exact hits d<=p, no split line',sorted(hits))

def bridge(p,f,d,q,r):
    n=(p+d)//f;v=(p*q+1)//f
    grid(p,f,(d,q),r)
    if not (n%2 or v%2):return d,q
    t=1 if v%2 and n%2 else 2
    a,b=d+f*r,q+t*f*r
    segment(p,f,(d,q),(a,b),r,t)
    if n%2==0:
        segment(p,f,(a,b),(a-f*r,b-f*r),r,1)
        a-=f*r;b-=f*r
    grid(p,f,(a,b),2)
    return a,b

def capped():
    for p,f,d,q,r in [(313,4,15,11,41),(179953,52,279,323,1733),
                      (12409,4,63,99,1559),(1364617,52,591,1155,13127)]:
        cert(p);cert(r)
        assert p%24==1 and p>=max(100,24*f) and max(d,q)**2<p
        assert state(p,f,d,q)==(r,0,1) and (p+d)//f==2*r
        z=(d+f*r,q+f*r)
        assert max(z)<p and state(p,f,*z)[0]==r*gcd(3,q)
        if q%3:
            cap=p+d+q
            assert q+2*f*r==cap and d+f*r<cap
            assert min(d,q)>0 and max(d,q)<f*r
            # Below cap the only positive moves off the endpoint or its
            # diagonal neighbor lead back to the other one.
            for a in ((d,q),z):
                others={(a[0]+s*f*r,a[1]+s*t*f*r) for s in (1,-1) for t in (1,2)}
                assert {x for x in others if 0<min(x) and max(x)<cap}=={(d,q),z}-{a}
            b=bridge(p,f,d,q,r)
            assert max(b)+4*f<=cap
            print('sharp cap',p,f,d,q,cap)
        else:
            b=bridge(p,f,*z,3)
            assert max(z)+6*f<=p and max(b)+4*f<=p
            print('escape via 3',p,f,d,q,b)
    assert runs(313,7,3)==2

def c2(p):
    rows=[]
    for d in ds(ff(p+2)):
        if d%8!=7:continue
        q=((p+2)//d+1)//2;g=(p+d)//8
        assert state(p,4,d,q)==(g,0,1)
        rows.append((d,q,g,len(ff(g))==1 and q%3!=0))
    return sorted(rows)

def exceptional():
    for p in [3888721,14270041]:
        cert(p)
        a=c2(p)
        assert len(a)==2 and all(z[-1] for z in a)
        print('C=2 all disconnected',p,ff((p+2)//3),a)
    assert any(not z[-1] for z in c2(313))
    # When 9 divides p+2, the split assignment 3|d,3|b has an even-g alternative.
    for p in primerange(257,3000):
        if p%24==1 and (p+2)%9==0 and c2(p):
            assert any(g%2==0 for d,q,g,_ in c2(p))
            print('C=2 factor-9 control',p,c2(p));break
    else:raise AssertionError

def analytic():
    def bounds(x):
        t=(x-1)/(x+1)
        lo=2*sum(t**(2*j+1)/(2*j+1) for j in range(24))
        return lo,lo+2*t**49/(49*(1-t*t))
    a,b=F('.499'),F('.722')
    assert b*bounds(F(2))[0]>F('.50045')
    assert b*bounds(b/a)[1]-b+a<F('.04373')
    print('subset margins OK')
    cert(337)
    assert sorted((e,340//e) for e in ds(ff(340)) if e%12==8)==[(20,17),(68,5)]
    assert not any(d%12==11 for d in ds(ff(340)))
    print('odd c guard at 337:',[(20,17),(68,5)])
    # Direct controls of the complement and even common factor.
    for p,c in [(313,4),(433,6),(2521,8),(169807029841,4)]:
        for e in ds(ff(p+c)):
            if (e+1+c)%(8*c):continue
            d,q=(p+c)//e,(e+1)//c
            g,err,_=state(p,4,d,q)
            assert not err and g%2==0 and g*c==(p+d)//4
            assert runs(p,d,q)==2
            print('even-g control',p,c,e,d,q,g)
            return
    raise AssertionError('need a positive control')

if __name__=='__main__':
    turn_controls()
    capped()
    exceptional()
    analytic()
