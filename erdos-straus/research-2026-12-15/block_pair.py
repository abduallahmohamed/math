"""Two isolated consecutive columns, and an independent test of the sign criterion."""
from math import gcd, isqrt, prod, factorial
from sys import argv
from subprocess import check_output
from fractions import Fraction
from sympy import primerange
from sympy.ntheory.modular import solve_congruence
from lift_gap import starts,F,lines,verify,all_rows
from reuse143 import five
from shared13 import cert,ff
from d143 import ds
from dual import triple
from lift_family import H,C0,M

p=1121232619802287441
def check_start():
    # The ten normalized forms used in the sieve need only one fixed index class.
    b=208*277*C0-506655
    step=130*M
    assert b%F in starts
    for q,(hn,hm) in H.items():
        from shared13 import reach
        for t,h,target in [(b+q,hn,{q-1,-b%q}),(b*q+1,hm,{q-1})]:
            assert step%(4*h*q)==t%(4*h)==0
            assert step%(4*h*prod(set(ff(step))))==0
            w=t//(4*h)
            assert gcd(w,step)==1
            assert not reach(q,ff(h)+[w])&target
    assert gcd(b,step)==1
    print('ten fixed cofactor tests',b,step)

def check_block():
    initial=sorted(int(solve_congruence((a,F),(-8,503*919))[0]) for a in starts)
    cases=[153301522923301201,209725361051718961,316881368342211121,
           361462776999917041,527076662237517841,p]
    if len(argv)>1:
        out=check_output([argv[1]],input=' '.join(map(str,initial))+'\n',text=True)
        assert list(map(int,out.split()))==cases
    for n in cases:
        five(n)
        counts=[len(list(lines(n,1,Q))) for Q in (63,115)]
        assert (counts==[2,2])==(n==p)
        print('full early misses, column sizes',n,*counts)
    for Q in (63,115):
        a=8*Q-1
        t,rem=divmod(p*Q+1,52*a)
        assert not rem
        d,e=(p+8)//a,a*p+8
        assert (p+d)//52==8*t and (p+e)//52==8*a*t
        assert (d*Q-1)//52==t and (e*Q-1)//52==a*a*t
        assert isqrt(p)<d<e
        assert sorted(h for h in ds(ff(a*t)*2) if (52*h+1)%Q==0)==[t,a*a*t]
        pairs=sorted(lines(p,1,Q))
        assert [r[0] for r in pairs]==[d,e]
        for row in pairs:
            assert list(lines(p,0,row[0]))==[row]
        print('Q, t factors, isolated d labels',Q,ff(t),d,e)
    assert next(r for r in all_rows(p,2193) if r[3]<min(r[1:3]))==(2193,383,12803,43)
    B,C=verify(p,383,12803,43,51)
    den=triple(p,2,(43,B,12803))
    assert sum(Fraction(1,x) for x in den)==Fraction(4,p)
    print('separate unlifted hit',383,12803,'denominators',*den)

def sign_control():
    P=prod(((p+b)//4)*((p*b+1)//4) for b in H)
    odd=P//(P&-P)
    neg=[q for q in primerange(3,102) if P%q and pow(q,(p-1)//2,p)==p-1]
    for i,r in enumerate(neg):
        for s in neg[i+1:]:
            m=r*s
            d=-p%(52*m);Q=pow(d,-1,52*m)
            u,v,h=(p+d)//52,(p*Q+1)//52,(Q*d-1)//52
            U,V,Z=u//m,v//m,h//m
            if not (1<Z<m and gcd(h,u)==m and gcd(m,U*V*Z)==1 and
                    gcd(Z*U*V,odd)==1 and V%2==0 and U%2 and pow(h,(p-1)//2,p)==1):continue
            assert (r,s,d,Q,Z)==(19,101,747,73071,547)
            cert(Z)
            assert Z==Q*U-V and Z==h//gcd(h,u*u)
            assert gcd(h,v)==gcd(u,v)==m and gcd(Z,U*V*m*P)==1
            assert h<m*m and max(d,Q)**2<p and u*u%h and v*v%h
            print('sign and size control r s d Q h common defect',r,s,d,Q,h,m,Z)
            return
    raise AssertionError

def parameters():
    e=Fraction
    assert (e(2501,1520))**2 < sum(e(1,factorial(j)) for j in range(8))
    assert e(1,4)+e(1,4*5000)<e(2501,10000)-e(25,1000000)
    assert 304+94+5<412 and 414+306+94<1000
    assert 1000-4*160<500
    assert 500000+2*160*5+2000<508000
    print('moment union exponent / available exponent',0.5036,0.508)
if __name__=='__main__':
    check_start()
    check_block()
    sign_control()
    parameters()
