"""One norm orbit per (v,x) and an exhaustive small-trace exclusion."""
from math import isqrt, gcd, lcm
from functools import lru_cache
from sympy import divisors, primerange
from shared13 import L

M=19*L
F_SET={1,3,9,13}
@lru_cache(None)
def reference(v,x):
    b=169*v*v-29887
    N=247*x
    r=13*((-105*v*pow(104,-1,19*x))%(19*x))
    assert (r*r-b)%N==0
    if b<0:
        for F in range(1,isqrt(N//(-b))+1):
            t=isqrt(N+b*F*F)
            for T in (t,-t):
                if T*T-b*F*F==N and (T-r*F)%N==0:return T,F
        return None
    assert b>4 and isqrt(b)**2!=b
    for s in (1,-1):
        # Convergents to (sqrt(b)-s*r)/N. Parity tracks the norm sign.
        P,Q=-s*r,N
        p,h=1,0
        q,k=0,1
        seen=set()
        i=0
        while (P,Q,i%2) not in seen:
            seen.add((P,Q,i%2))
            a=(P+isqrt(b)+(Q<0))//Q
            p,h=a*p+h,p
            q,k=a*q+k,q
            P=a*Q-P
            assert (b-P*P)%Q==0
            Q=(b-P*P)//Q
            T=s*N*p+r*q
            assert T*T-b*q*q==(-1)**(i+1)*Q*N
            if Q==(-1)**(i+1):
                assert T*T-b*q*q==N and (T-r*q)%N==0
                return T,q
            i+=1
    return None

@lru_cache(None)
def unit(b):
    a=isqrt(b)
    p,h=1,0
    q,k=0,1
    P,Q=0,1
    while True:
        m=(P+a)//Q
        p,h=m*p+h,p
        q,k=m*q+k,q
        if p*p-b*q*q==1:return p,q
        P=m*Q-P
        assert (b-P*P)%Q==0
        Q=(b-P*P)//Q

def member(v,x,n):
    b=169*v*v-29887
    T,F=reference(v,x)
    h,k=unit(b)
    if n<0:k=-k
    j=abs(n)
    while j:
        if j%2:T,F=T*h+b*F*k,T*k+F*h
        j//=2
        if j:h,k=h*h+b*k*k,2*h*k
    if F<0:T,F=-T,-F
    G,r=divmod(8*T+105*v*F,19*x)
    assert not r and T*T-b*F*F==247*x
    return F,G

def labels(v,x,F,G):
    y=(v*v+9152)//x
    d,r=divmod(76+19*v*F*G-y*F*F,4)
    q,s=divmod(44+11*v*F*G-x*G*G,4)
    assert not r and not s and d>0 and q>0
    assert d%572==123 and q%572==479 and d*q==1+572*(F*G)**2
    assert (d-19)%F==0 and (11*d-1)%G==0
    assert 11*d+19*q-210==52*v*F*G
    assert 121*d+q-22==52*x*G*G and d+361*q-38==52*y*F*F
    return d,q

def orbit_mod(v,x,p):
    # Reduce the pair T,F modulo enough to divide the numerator for G.
    b=169*v*v-29887
    T,F=reference(v,x)
    h,k=unit(b)
    m=19*x*p
    h%=m;k%=m
    t,f=T%m,F%m
    out=[]
    while not out or (t,f)!=(T%m,F%m):
        g,r=divmod(8*t+105*v*f,19*x)
        assert not r
        out.append((f%p,g%p))
        t,f=(t*h+b*f*k)%m,(f*h+t*k)%m
    return next(out[:d] for d in divisors(len(out)) if out==out[:d]*(len(out)//d))

def passes(x,p,f,g):
    if p in (3,5,7,11,13,19) and (f*g)%p==0:return False
    if p==11:return g in (1,6) and x*g*g%11==9
    if p==19:return f in F_SET
    if p==101:return f!=0 and g!=0 # 101 is 6 mod 19 and 2 mod 11
    return True

def eliminate(v,x,primes):
    for ps in [(p,) for p in primes]+[(11,101)]:
        tables={p:orbit_mod(v,x,p) for p in ps}
        period=lcm(*(len(z) for z in tables.values()))
        if not any(all(passes(x,p,s*z[n%len(z)][0]%p,s*z[n%len(z)][1]%p)
                       for p,z in tables.items())
                   for n in range(period) for s in (-1,1)):
            return ps,period
    return None

def small():
    out=[]
    for v in range(1,146,2):
        if gcd(v,143)>1:continue
        for x in map(int,divisors(v*v+9152)):
            if v>35 and x!=9:continue
            if x%8!=1 or x%11 not in (3,9) or pow(x,6,13)!=1:continue
            a=reference(v,x)
            if a is None:result='no norm seed'
            else:
                print('seed',v,x,'bit lengths',a[0].bit_length(),a[1].bit_length())
                rejected=eliminate(v,x,[19,3,7,101])
                if rejected:result=('excluded by prime, period',*rejected)
                else:
                    out.append((v,x))
                    result='survives this filter'
            print('trace pair',v,x,result)
    assert out==[(35,1153),(145,9)]

def lower_bound(v,x,limit,cutoff,counts):
    T,F=reference(v,x)
    b=169*v*v-29887
    h,k=unit(b)
    assert T>0 and F>0 and T*k>F*h
    if v==35:assert (T,F)==(5517927463351043,13110526076279)
    assert v==35 or (v==145 and orbit_mod(v,x,19)==[(1,7)])
    left=[]
    for n in range(1-limit,limit):
        f,g=member(v,x,n)
        if min(f,g)<1 or gcd(f*g,M)!=1 or f%19 not in F_SET or g%11!=1:continue
        r=next((p for p in primerange(23,cutoff+1) if
                (f%p==0 and p%19 not in F_SET) or (g%p==0 and p%11!=1)),None)
        assert r
        left.append((n,int(r)))
    print('indices remaining, forbidden prime',left)
    assert len(left)==counts
    for n in [-limit,limit]:
        f,g=member(v,x,n)
        f1,g1=member(v,x,n+(-1 if n<0 else 1))
        assert f1>f>0 and g1>g>0
        if v==35:assert f>=2**21022 and g>=2**21016
        else:assert f*g>=2**78420
        if v==35 and n==-141:
            assert f%47==0 and (f//47)%19==12
        print('boundary',n,'bits of F and G',f.bit_length(),g.bit_length())

if __name__=='__main__':
    assert all(((121*d+29*pow(d,-1,32)-22)//4)%8==5 and
               ((d+361*29*pow(d,-1,32)-38)//4)%8==5 and
               ((11*d+19*29*pow(d,-1,32)-210)//4)%2 for d in range(3,32,4))
    small()
    lower_bound(35,1153,141,1847,7)
    lower_bound(145,9,132,7853,15)
