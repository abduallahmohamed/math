"""Two independent complete enumerations of the grid at small r."""
from math import gcd,isqrt
from sympy import divisors
from monotone_seed import info,step,check
from promotion import lucas
p=1489321
lucas(p)
assert p%1560==1081 and next(d for d in range(3,40,4) if pow(d,p//2,p)==p-1)==39
def scan(t):
    for g in range(1,(19*p+1)//(52*(19-t))+1):
        m=p//(52*g)+1
        f=52*g*m-p
        Q,e=divmod(52*g*t+1,f)
        if not e and Q%52==19 and gcd(m,t)==1:yield (m,g,f,Q)
def split(t):
    T=isqrt(p//52)+1
    for m in range(1,T+1):
        if gcd(m,t)>1:continue
        for f in divisors(t*p+m):
            g,e=divmod(p+f,52*m)
            if e:continue
            Q,e=divmod(52*t*g+1,f)
            if not e and Q%52==19:yield (m,g,f,Q)
    for g in range(1,(p-1)//(52*T)+1):
        f=52*g-p%(52*g)
        Q,e=divmod(52*g*t+1,f)
        m=(p+f)//(52*g)
        if m>T and not e and Q%52==19 and gcd(m,t)==1:yield (m,g,f,Q)
for t in range(1,7):
    L=sorted(scan(t))
    assert L==sorted(split(t))
    wins=[]
    for m,g,f,Q in L:
        N,M,H,e,R=info(p,f,Q)
        assert (N,M,H,R)==(13*g*m,13*g*(m*Q-t),13*g*t,13*g)
        assert (e==0)==(13*g%t==0)
        if not e:
            wins.append((f,Q))
            assert step(p,(f+52,Q+52),13,1)==(f,Q)
            check(p,f,Q)
    assert bool(wins)==(t==6) and bool(L)==(t>=4)
    print('r, all (m,g,f,Q), winning (f,Q)',t,L,wins)
assert info(p,11,19)[3:]==(13,13) and info(p,219,747)[3:]==(29913,13)
print('legal last step',step(p,(219,747),13,1),check(p,167,695))
