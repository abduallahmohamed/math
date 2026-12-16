"""Exact source-row bridge with variable D. No primality heuristics."""
from math import gcd,isqrt
from anchor25 import check,cert,divs,ff,witness,starts,M
from shared13 import reach
from fractions import Fraction

def patterns(n):
    # All rows of given quotient compatible with at least one base.
    for u in range(1,n+1):
        if gcd(n,u)>1:continue
        for v in range(u,n*n//(2*u)+1):
            if gcd(n,v)>1:continue
            for t in divs(n*(u+v)):
                D,s=divmod(t+n*n,4*u*v)
                if s or D*u*v*2>n*n:continue
                G,s=divmod(D*(u+v),t)
                if s:continue
                A=n*(u+v)//t
                d,Q=4*G*u-1,4*G*v-1
                assert A*D==G*n and d*Q==4*A*A*D+1
                for f,k in sorted({(d,Q),(Q,d)}):
                    if any((b+f)%gcd(4*G*n,M)==0 for b in starts):
                        yield A,D,f,k,G

def transfer(p,G,n):
    F=(p-1)//4
    assert F%G==0 and 2<=n<p
    h=F//G
    if 2*h<n or gcd(h,n)>1:return
    u=(-h)%n
    v=h*pow(p,-1,n)%n
    if 2*u*v>n:return
    A,t=divmod(4*G*u*v-u-v,n)
    assert A>0 and not t
    if G%A:return
    E=G//A
    s=4*E*u*v-n
    assert s>0 and A*s==u+v
    assert Fraction(4,n)==sum(Fraction(1,z) for z in [u*v*E,n*u*A*E,n*v*A*E])
    C=(h+u)//n
    row,den=witness(p,A,C,4*G*u-1,2)
    assert row[-2:]==(n*E,4*G*v-1) and gcd(A*n*E,F)==G
    return (u,v,E,s),row,den

def prime_failure():
    p=39769
    cert(p)
    assert p%24==1
    F=(p-1)//4
    # Independent exhaustive trial division, including 2.
    primes=[n for n in range(2,2*F+1) if all(n%k for k in range(2,isqrt(n)+1))]
    gs=divs(F)
    tests=0
    for n in primes:
        for G in gs:
            if 2*(F//G)<n:break
            tests+=1
            assert transfer(p,G,n) is None
    print('prime quotient failure',p,len(primes),'primes',tests,'pairs')
    print('composite replacement',51,transfer(p,3,51))
    assert transfer(p,3,51)[1]==(2,3,10852,65,51,167)
    assert (p+11)//4==9*13*85 and (9+13)%11==0

def required_both():
    p=1643508409
    cert(p)
    assert p%24==1
    for q in range(3,20,4):
        N=(p+q)//4
        assert reach(q,ff(N)).isdisjoint({q-1,(-p)%q})
        assert q-1 not in reach(q,ff((p*q+1)//4))
    gs=divs((p-1)//4)
    for G in gs:
        q=4*G-1
        for n in ((p+q)//4,(p*q+1)//4):
            assert all((x+1)%q for x in divs(n))
    print('neither endpoint 1',p,'G choices',len(gs),transfer(p,3,137))
    assert transfer(p,3,137)[0]==(3,4,3,7)

def small():
    out={n:sorted(patterns(n)) for n in range(1,24)}
    assert all(not out[n] for n in range(1,17))
    assert all(not out[n] for n in range(18,23))
    assert len(out[17])==4 and all(min(d,Q) in (3,7) for A,D,d,Q,G in out[17])
    print('compatible below 23',out[17])
    p=169807029841
    check(p)
    hit=transfer(p,9,23)
    assert hit[0]==(2,1,3,1) and (3,69,71,35,9) in out[23]
    print('attained',p,hit)
    assert transfer(p,9,13) is None
    assert 4*1*2*2==13+3 and 1+2==3

if __name__=='__main__':
    small()
    required_both()
    prime_failure()
