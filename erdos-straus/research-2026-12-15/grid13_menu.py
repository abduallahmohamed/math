"""Exact test for the quotient restriction, and local checks of the menu lemma.
No assumption about prime tuples is used by the computations."""
from math import gcd,isqrt
from sympy import divisors, isprime, primerange
from sympy.ntheory.modular import crt
from monotone_seed import check,step,info
from promotion import lucas

def split(p,x):
    z=4*x
    T=isqrt(p//z)+1
    S=set()
    for m in range(1,T+1):
        for f in divisors(x*p+m):
            if (p+f)%(z*m):continue
            k=(p+f)//(z*m)
            Q,r=divmod(4*x*x*k+1,f)
            if not r and Q%52==19:S.add((m,k,f,Q))
    for k in range(1,(p-1)//(z*T)+1):
        m=p//(z*k)+1
        if m<=T:continue
        f=z*m*k-p
        Q,r=divmod(4*x*x*k+1,f)
        if not r and Q%52==19:S.add((m,k,f,Q))
    return sorted(S)

p=17126761
lucas(p)
assert p%1560==1081 and next(d for d in range(3,40,4) if pow(d,p//2,p)==p-1)==39
A=split(p,13)
assert A==[(14,23526,167,95231),(3261,101,11,6207)]
assert not split(p,1)
for m,k,f,Q in A:
    assert m>1 and not isprime(m)
    assert step(p,(f+52,Q+52),13,1)==(f,Q)
    print('A only, m,k,f,Q and denominators',m,k,f,Q,check(p,f,Q))
# Special off-grid B rule on the narrow progression.
p0,L=map(int,crt([1441440,47],[1238161,23]))
p=next(i for i in range(p0,p0+1000*L,L) if isprime(i)
       and next(d for d in range(3,40,4) if pow(d,i//2,i)==i-1)==39)
lucas(p)
f,m=47,24
k=(p+f)//(4*m)
Q=(4*k+1)//f
assert p%96==49 and 4*m*k==p+f and Q%52==19 and 0==info(p,f,Q)[3]
den=check(p,f,Q)
assert info(p,f,Q)[4]%13
g=4*den[1]-p
assert step(p,(g+52,Q+52),13,1)==(g,Q)
print('off-grid B, p,f,Q,other f',p,f,Q,g)

def v(n,r):
    a=1
    while n%r==0:
        a*=r
        n//=r
    return a

# Test the small f or small y exclusion by checking every content divisor.
# At any given m these are residues of p at just the relevant prime powers.
for m in range(1,1001):
    for x in (1,13):
        if x==13 and m%13==0:continue
        c=m+13 if x==13 else (m+1)//v(m+1,13)*v(m+2,13)
        z=4*x*m
        a=v(z,13)
        P=1 if a==1 else 1+z//a*pow(z//a,-1,a)
        assert (P-2)%a==0 and (P-1)%(z//a)==0
        for b in divisors(c):
            assert (P+b)%z
            assert (b+x)%(52*m)!=19*m
print('small-factor checks through m=1000')
# CRT illustration. The two fresh primes impose A and B, with m=1.
C=6
S=list(primerange(2,max(32,4*169*C+1)))
powers=[r**(len(bin(4*169*C))) for r in S]
R,T=[r for r in primerange(max(S)+1,max(S)+5000) if r%52==11][:2]
P,L=map(int,crt(powers+[R,T],[2 if r==13 else 1 for r in S]+[-pow(13,-1,R),-1]))
assert gcd(P,L)==1 and P%1560==1081
for x,f in ((13,R),(1,T)):
    for n in (P,P+L):
        k=(n+f)//(4*x)
        Q=(4*x*x*k+1)//f
        assert f>C and Q%52==19 and 4*x*k==n+f and f*Q==4*x*x*k+1
        assert info(n,f,Q)[3]==0
print('CRT identities at two representatives, no primality assumption, R and S',R,T)
