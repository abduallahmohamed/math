"""Direct formulas restricted to the 1081 branch. Examples test only the indicated residues."""
from math import gcd
from sympy import isprime
from common_prime import cert
from monotone_seed import check, info

def formula(p):
    if p%9==1:
        d,H=143,(p+143)//18
        return d,(4*H+1)//d,H
    if p%9==7:
        z=(p+11)//468
        assert z%11==2
        H=13*z*z
        return 11,(4*H+1)//11,H
    if p%7==4:
        z=(19*p+1)//1820
        return (4*z+1)//19,19,z
    if p%7==2:
        H=13*((p+63)//8)
        return 63,(4*H+1)//63,H
    return None

period=720720
classes=[p for p in range(1081,period,1560) if p%16==p%11==1 and p%7 in (1,2,4)]
assert len(classes)==9 and [p for p in classes if formula(p) is None]==[517441]
for a in classes:
    p=next(n for n in range(a,a+period*100,period) if isprime(n))
    cert(p)
    hit=formula(p)
    if hit is None:
        print(a,p%9,p%7,'no formula tested')
        continue
    f,Q,H=hit
    N,M,h,e,R=info(p,f,Q)
    assert h==H and f<min(p,4*R) and e==0
    print(a,p%9,p%7,'prime,exit,denominators',p,f,Q,check(p,f,Q))

from common_prime import signed
p=517441
assert p%32==1 and (p+104)%63==0
certified=next(n for n in range(p,p+1441440*100,1441440) if isprime(n))
cert(certified)
z=(certified+63)//416
Q=(4*z+1)//63
assert info(certified,63,Q)[2:]==(z,0,z)
print('extra branch',certified,63,Q,check(certified,63,Q))
p+=period
assert p%32==17 and p%63==22
z=(p+63)//208
assert z%63==31
allowed=[r for r in range(1,63) if gcd(r,63)==1 and -p%63 not in signed([2,2,13,r,z*pow(r,-1,63)],63)]
assert allowed==[1,31] and 31**2%63 not in allowed
assert -p%63 not in signed([2,2,13,31],63)
print('remaining class, period, allowed divisors',p,2*period,allowed)

# The earlier large-prime test on N_63 has only one possible t.
from sympy import divisors
assert [t for t in divisors(52**2) if (52*31+t)**2%63==0]==[26]
for p in (556192561,239075761):
    cert(p)
    assert p%1441440==1238161
    Z=(p+63)//208
    k,rem=divmod(2*Z+1,63)
    assert rem==0
    H=1638*k*k
    Q,rem=divmod(4*H+1,167)
    assert (rem==0)==(p%167 in (63,104))
    if rem:
        print('167 failed divisibility control',p,p%167,rem)
    else:
        assert info(p,167,Q)[4]==1638*k
        assert (p*Q+1)%(4*Z)==0
        print('167 direct control',p,p%167,Q,check(p,167,Q))

# Different target. The last two denominators are multiples of p.
from fractions import Fraction
for p in (556192561,239075761):
    Z=(p+63)//208
    k=(2*Z+1)//63
    ds=52*Z,26*p*k,52*p*Z*k
    assert 4*ds[0]==p+63 and 63*k==2*Z+1
    assert sum(Fraction(1,d) for d in ds)==Fraction(4,p)
    assert sum(Fraction(1,d) for d in (ds[0],ds[1]+1,ds[2]))!=Fraction(4,p)
    print('F1 only as a construction',p,ds)
