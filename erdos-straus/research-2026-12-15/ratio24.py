"""Necessary local conditions on the branch p=24R+1; finite screens only."""
from math import gcd
from sympy import divisors,primerange,isprime
pairs=[(a,d//a) for d in divisors(24) for a in divisors(d)]
def hit(p,L):
    for a,b in pairs:
        m=4*a*b
        for e in divisors(gcd(a*p+b,L)):
            if (p+e)%m==0 or (L%(m*e)==0 and (p+(a*p+b)//e)%m==0):
                return True
    return False
for L in (96,2304,80640):
    ok=[p for p in range(25,L,24) if gcd(p,L)==1 and gcd((p-1)//24,L//24)==1 and not hit(p,L)]
    print('period, survivors, least',L,len(ok),min(ok))
assert len(ok)==64 and min(ok)==1129
count=0
for R in primerange(6913,2000000):
    p=24*R+1
    if not isprime(p):continue
    count+=1
    assert any((p+f)%(4*a*b)==0 for a,b in pairs for f in divisors(a*p+b))
print('actual primes with an ab|24 exit',count)
