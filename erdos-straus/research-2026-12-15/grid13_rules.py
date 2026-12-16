"""Check direct one-step rules on the remaining progression.
Examples meet congruence and F requirements only, not all earlier misses."""
from math import gcd
from sympy import isprime
from sympy.ntheory.modular import solve_congruence
from promotion import lucas
from monotone_seed import step,check,info

L=1441440
A=1238161
for Q,x,y,J,r,b in ((19,13,25,5,25,21),(175,143,32,8,128,49),
                     (175,1573,2,11,121,56),(279,4459,5,49,343,134)):
    assert Q%52==19 and gcd(x,y)==1 and x%13==0 and (x+y)%Q==0
    assert x*y//gcd(x*y,(Q+1)*(2*Q+1)//4)==J
    a,S=map(int,solve_congruence((A,L),(b,r)))
    assert S%(4*x*y)==0 and (a*Q+1)%(4*x*y)==0
    assert all(((p*Q+1)%(4*x*y)==0)==(p%r==b) for p in range(A,S,L))
    p=next(n for n in range(a,a+10000*S,S) if isprime(n)
           and next(t for t in range(3,40,4) if pow(t,n//2,n)==n-1)==39)
    lucas(p)
    M=(p*Q+1)//4
    H=M*x//y
    f=(4*H+1)//Q
    assert info(p,f,Q)[2]==H and step(p,(f+52,Q+52),13,1)==(f,Q)
    print('modulus,residue,J,p,f,Q,denominators',r,b,J,p,f,Q,check(p,f,Q))

# The first Q with an exit can require a split on both sides.
from common_prime import divs,ff,signed
p=3671761
lucas(p)
assert p%1560==1081 and next(t for t in range(3,40,4) if pow(t,p//2,p)==p-1)==39
for Q in range(19,228,52):
    M=(p*Q+1)//4
    G=gcd(M,(Q+1)*(2*Q+1)//4)
    Z=M//G
    A=signed(ff(G),Q)
    ones=[b for b in divs(Z) if -b%Q in A]
    assert bool(ones)==(Q==227)
    if Q==19:
        pairs=[(a,b) for a in divs(M) for b in divs(M//a) if a<b and (a+b)%Q==0 and gcd(a,b)==1]
        assert pairs==[(895,1499)] and ff(Z)==[179,1499] and G==65
        H=M*895//1499
        print('both sides',p,Q,pairs,check(p,(4*H+1)//Q,Q))
    if Q==227:
        assert 58713 in ones
        print('one side',p,Q,G,Z,58713)
