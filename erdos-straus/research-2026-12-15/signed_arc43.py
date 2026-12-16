"""Replay the 43 reduction, the finite obstruction and the one-move criterion."""
from math import gcd
from sympy import divisors, factorint
from shared13 import cert, ff
from signed_escape43 import w, D
from monotone_seed import info, step, check

P = 97*D
a = w+D*((4-w)*pow(D,-1,97)%97)
assert gcd(a,P)==1 and a%172==5 and a%24==1
assert gcd((a+167)//172,P//172)==6 and (P//172)%36==0
cert(167)
cert(43)


def verify(p, x, i):
    A = (p+167)//172
    assert p%172==5 and A*A%x==0 and i in (1,2)
    H = 43**i*x
    Q, rem = divmod(4*H+1,167)
    assert rem==0 and Q%172==103
    start = (339,103+172*A*A)
    N, _, H0, e, g = info(p,*start)
    assert H0>N*N==e and g%43==0
    slope, rem = divmod(start[1]-Q,172)
    assert rem==0 and slope>0
    assert step(p,start,43,slope)==(167,Q)
    check(p,167,Q)
    return Q


def reduction():
    p = 788117970292285620205969
    L = 956387204105370657668848800
    cert(p)
    assert p%P==a and gcd(p,L)==1 and L%P==L%(172*177)==0
    roots = [u for u in range(167) if (172*u*u+1)%167==0]
    assert roots==[10,157] and all(L%(172*u)==0 for u in roots)
    assert [(p+167)//172%u for u in roots]==[8,114]
    rows = [(t,f,(172*t*t+1)//f) for t in range(1,178)
            for f in divisors(172*t*t+1)
            if f%172==167 and (p+f)%gcd(L,172*t)==0]
    assert rows==[(177,167,32267)]
    assert verify(p,177**2,1)==32267
    print('minimum on progression',rows)
    p = 10857092536762546165309969
    cert(p)
    assert p%P==a
    Q = verify(p,678**2,1)
    assert Q==473447
    x,y,z = check(p,167,Q)
    F = 4*y-p
    assert F>p and check(p,F,Q)==(y,x,z)
    check(p,183,3)
    for b,n,want in [(167,x,[Q]),(F,y,[Q]),(Q,(p*Q+1)//4,[167,F])]:
        ff(n)
        hs = divisors(n*n)
        out = [(4*h+1)//b for h in hs if (4*h+1)%b==0]
        assert out==want
        print('fixed label',b,'divisors',len(hs),'neighbors',out)


def menu():
    # Preserve all valuations at primes dividing P, before choosing the other residues.
    p = a+P
    assert min(q for q in range(2,48) if P%q and len(ff(q))==1)==47
    smooth = []
    for j in range(21):
        f,Q = 167+172*j,103+172*j
        row = []
        for b,n in [(f,p+f),(Q,p*Q+1)]:
            assert n%172==0
            n //= 172
            h = 1
            while (g:=gcd(P,n))>1:
                h *= g
                n //= g
            assert all((172*t*t+1)%b for t in divisors(h))
            row.append(h)
        smooth.append(tuple(row))
    print('smooth parts',smooth)
    # Positive control: the alternative lift does allow a smooth solution.
    assert (a+1199)%(172*2624)==0 and (172*2624**2+1)%1199==0
    check(a,1199,(172*2624**2+1)//1199)


def residues(L,m):
    S = {1}
    for r in L:
        S = {s*pow(r,i,167)%167 for s in S for i in range(m+1)}
    return S


def arcs():
    assert pow(2,83,167)==1 and pow(2,48,167) in (3,164)
    assert pow(2,48,167)==3 and pow(2,28,167) in (10,157)
    assert pow(2,56,167)==100
    def length(v):
        return abs((v+41)%83-41)
    lengths = [(length(k)+length(48*k),k) for k in range(1,42)]
    assert min(lengths)==(11,7)
    assert [k for l,k in lengths if l==11]==[7]
    S = residues([2,3]+[79]*18+[241]*52,1)
    assert set(range(1,167))-(S|{167-r for r in S})=={10,157}
    B = {(i+48*j)%83 for i in range(3) for j in range(3)}
    assert len(B)==9
    def arc(d,n):
        return {(b+d*i)%83 for b in B for i in range(n+1)}
    small = [(d,len(arc(d,32))) for d in range(1,42) if len(arc(d,32))<=61]
    assert small==[(12,55),(33,61)]
    assert {v*pow(12,-1,83)%83 for v in arc(12,31)}==set(range(54))
    assert {v*pow(33,-1,83)%83 for v in arc(33,32)}=={i%83 for i in range(-10,51)}
    assert {r for r in range(1,167) if r*r%167 in (pow(2,12,167),pow(2,-12,167))}=={60,64,103,107}
    assert pow(2,6,167)==64 and pow(2,-6,167)==107
    assert 103**3*9%167==60**3*6%167==80==(-pow(4*43**2,-1,167))%167
    U = residues([2,3]+[101]*33+[43]*20,2)
    assert set(range(1,167))-U=={80,100,125}
    print('normalized minimum',min(lengths),'short arcs',small,'missing',sorted(set(range(1,167))-U))


if __name__=='__main__':
    reduction()
    menu()
    arcs()


def joint():
    p = a+90*P
    cert(p)
    A = (p+167)//172
    m = (103*p+1)//172
    assert m==103*A-100 and gcd(A,m)==2
    primes = sorted(set(ff(A)+ff(m)),reverse=True)
    print('joint miss',p,primes)
    assert all((4*h+1)%167 for h in divisors((43*A)**2))
    assert all((4*h+1)%103 for h in divisors((43*m)**2))
    # Both orientations: t_small < p/86, t_other = (p*t_small+s)/f.
    # s*t_small < p/86, so t_other < (p*p+p)/(86*167).
    cap = (p*p+p)//(86*167)

    def smooth(bound,i):
        if i==len(primes):
            yield 1
            return
        u = 1
        while u<=bound:
            for v in smooth(bound//u,i+1):
                yield u*v
            u *= primes[i]

    def hit(t):
        b = 172*t
        v = b*t+1
        f,Q = (-p)%b,pow(-p,-1,b)
        return v%f==0 or v%Q==0

    n = 0
    for t in smooth(cap,0):
        n += 1
        assert not hit(t), t
    t = 733316174565062049
    f,Q = 1199,(172*t*t+1)//1199
    assert hit(t) and (p+f)==172*t*656
    assert f*Q==172*t*t+1
    start = f+172,Q+172
    assert info(p,*start)[3] and step(p,start,43,1)==(f,Q)
    check(p,f,Q)
    print('smooth factors tested',n,'through',cap,'outside hit',t,ff(t),f,Q)


if __name__=='__main__':
    joint()


def fixed_or_adaptive():
    for n in [90,265]:
        p = a+n*P
        cert(p)
        A,m = (p+167)//172,(103*p+1)//172
        cert(A//6)
        ff(m)
        assert all((4*h+1)%167 for h in divisors((43*A)**2))
        assert all((4*h+1)%103 for h in divisors((43*m)**2))
        v = p*p+172*6**2
        ff(v)
        exits = [f for f in divisors(v) if (p+f)%1032==0]
        print('index',n,'s=6 exits',exits)
        if n==90:
            assert not exits
            assert (A+6)%656==0
            continue
        for j in (6,12):
            ff(A+j)
            assert all((172*t*t+1)%(167+172*j) for t in divisors(A+j))
        f = 31666144578071
        assert f in exits
        t = (p+f)//1032
        Q = (172*t*t+1)//f
        assert f*Q==172*t*t+1
        check(p,f,Q)
        assert step(p,(f+172,Q+172),43,1)==(f,Q)
        assert (A+6)%6==0


if __name__=='__main__':
    fixed_or_adaptive()
