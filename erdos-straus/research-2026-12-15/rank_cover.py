"""Periodic obstructions in two restricted F2 families. Python 3, SymPy and the GMP helper."""
from math import gcd,isqrt
from subprocess import check_output
from sys import argv
from sympy import primerange
from trace143 import member,reference,unit,labels,orbit_mod
from barrier143 import entries
from shared13 import L,ff,reach,cert

R=10**7
P=4133
J=(P-1)//2
CASES=[(35,1153,-361,7007681273041),(145,9,311,59052546001)]

def exponents():
    S=B=1
    for p in primerange(2,P):
        t=p
        while t*p<=R//2:t*=p
        S*=t
        B*=p**((2*J-1)//(p-1))
    assert (S.bit_length(),B.bit_length(),(S*B).bit_length())==(9321,43808,53129)
    return S,B

def power(a,c,b,n,m):
    h=1;k=0
    while n:
        if n%2:h,k=(a*h+b*c*k)%m,(a*k+c*h)%m
        a,c=(a*a+b*c*c)%m,2*a*c%m
        n//=2
    return h,k

def lucas(lines):
    data=''.join(f'{h:x} {e:x} {m:x}\n' for h,e,m in lines)
    out=check_output([argv[1]],input=data,text=True).splitlines()
    assert len(out)==len(lines)
    return [tuple(int(x,16) for x in row.split()) for row in out]

def controls():
    lines=[];expected=[]
    for v,x,a,_ in CASES:
        b=169*v*v-29887
        h,k=unit(b)
        for t in (1,2,3,7,13,61,128,399,462,1309):
            for m in (53,1847,7853,12345678901234567891,2**109+31):
                # (h + sqrt(h^2-1))^t has second coefficient U_t.
                c,d=power(h,1,h*h-1,t,m)
                lines.append((h,t,m))
                expected.append((gcd(d,m),gcd(c-1,m)))
    assert lucas(lines)==expected
    assert any(1<g[0] for g in expected) and (1,1) in expected
    print('direct powering controls',len(lines))
    # The two earlier anchors fail at these ranks.
    for v,x,n,r,t in [(35,1153,-51,1847,462),(145,9,131,7853,1309),
                        (145,9,311,23649249181,11824624591)]:
        f,g=member(v,x,n)
        cert(r)
        assert f%r==0
        b=169*v*v-29887
        h,k=unit(b)
        assert power(h,k,b,t,r)[1]==0
        assert all(power(h,k,b,t//q,r)[1] for q in set(ff(t)))
        print('factor and exact rank',r,t)
    assert (23649249181+13)%19==0

def sieve():
    good=bytearray(b'\1')*(R+1)
    good[:2]=b'\0\0'
    for d in range(2,isqrt(R)+1):
        if good[d]:good[d*d::d]=bytes(1+(R-d*d)//d)
    assert sum(good)==664579
    return good

def vectors(v,x,n):
    b=169*v*v-29887
    t,f=reference(v,x)
    h,k=unit(b)
    sign=1 if n>=0 else -1
    for _ in range(abs(n)):
        t,f=t*h+b*f*k*sign,f*h+t*k*sign
    f*=sign;t*=sign
    g,z=divmod(8*t+105*v*f,19*x)
    y=(v*v+9152)//x
    u,r=divmod(105*v*g-11*y*f,8)
    assert not z and not r and (f,g)==member(v,x,n)
    assert t*t-b*f*f==247*x and u*u-b*g*g==143*y
    return t,f,u,g

def count_large(v,x,n,good):
    # If a base-step class hits, the corresponding vector to power q is scalar.
    b=169*v*v-29887
    t,f,u,g=vectors(v,x,n)
    y=(v*v+9152)//x
    stats=[]
    for q in primerange(P,7000):
        excluded=0
        for two in range(2*q,R+2,2*q):
            for sign in [-1,1]:
                r=two+sign
                if r>R or not good[r] or pow(b,(r-1)//2,r)!=sign%r:continue
                for norm,h,k in [(247*x,t,f),(143*y,u,g)]:
                    if pow(norm,(r-1)//2,r)!=1:continue
                    if not power(h%r,k%r,b,q,r)[1]:excluded+=1
        stats.append((q-excluded,q,excluded))
    assert min(stats)[0]>=P
    assert (7000-P)*7000>2*(R+1)
    print('large primes q checked',len(stats),'minimum slack, q, upper bound',min(stats))

def progression(v,x,n,a):
    f,g=member(v,x,n)
    d,q0=labels(v,x,f,g)
    A=f*g
    m=22003990968960
    assert a%L==3956401 and a%19==(1 if v==35 else 17)
    assert a%128==81 and all(a%r==1 for r in (23,41,71))
    assert gcd(m,572*A*A)==572 and (a+d)%572==0
    assert (f%19,g%11)==((3 if v==35 else 1),1)
    forms=[(a,m)]
    for (q,i,h,w),(_,_,_,t) in zip(entries(a),entries(a+m)):
        assert w%h==0 and (t-w)%(q*h)==0
        forms.append((w//h,(t-w)//h))
        e=f if (q,i)==(19,0) else g if (q,i)==(11,1) else 1
        # The class representative need not itself be divisible by e.
        rest=(w//h)*pow(e,-1,q)%q
        target={q-1} if i else {q-1,-a%q}
        assert not reach(q,ff(h)+[e,rest]) & target
        assert not reach(q,ff(h)+[w//h]) & target
    assert len(forms)==23
    test=[2,3,5,7,11,13,17,19,23,41,71]
    assert set(ff(m))<=set(test)
    counts=[sum(all((u+w*j)%p for u,w in forms) for j in range(p)) for p in test]
    assert min(counts)>0
    print('CRT representative',a,'local counts',counts)

if __name__=='__main__':
    S,B=exponents()
    print('base and auxiliary bits',S.bit_length(),B.bit_length(),(S*B).bit_length())
    controls()
    good=sieve()
    for v,x,n,a in CASES:
        b=169*v*v-29887
        h,k=unit(b)
        assert all(S%p==0 for p in ff(b*247*x*143*((v*v+9152)//x)))
        assert all(S%len(orbit_mod(v,x,p))==0 for p in (16,3,5,7,11,13,19))
        f,g=member(v,x,n)
        assert gcd(f*g,k)==1
        print('orbit and anchor',v,x,n,'bits of F,G',f.bit_length(),g.bit_length())
        progression(v,x,n,a)
        count_large(v,x,n,good)
        if '--quick' not in argv:
            result=lucas([(h,S*B,f*g)])[0]
            print('Lucas gcd and companion gcd',result,flush=True)
            assert result==(1,1)
