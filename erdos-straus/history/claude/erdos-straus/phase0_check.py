"""Phase 0 sanity check for Erdős–Straus: 4/n = 1/x + 1/y + 1/z.
1. Mordell-type covering: which residues mod 840 are NOT handled by the classical identities.
2. Direct exact search for primes in those classes below a small bound; how deep the search has to go."""
from fractions import Fraction as F
from sympy import primerange, divisors
import time
# classes solved by classical identities (as listed on the Wikipedia page): n = 2 mod 3, 3 mod 4, 2/3 mod 5, 3/5/6 mod 7, 5 mod 8
solved=lambda n: n%3==2 or n%4==3 or n%5 in (2,3) or n%7 in (3,5,6) or n%8==5 or n%2==0 or n%3==0 or n%5==0 or n%7==0
left=[r for r in range(840) if not solved(r)]
print("residues mod 840 not covered by classical identities:",left)
def decompose(n):
    """smallest x, then split 4/n - 1/x = a/b into two unit fractions via divisors of b^2 (exact)."""
    x=n//4+1
    while True:
        r=F(4,n)-F(1,x); a,b=r.numerator,r.denominator
        for d in divisors(b*b):                      # 1/y + 1/z = a/b  <=>  (a*y-b)(a*z-b) = b^2
            if d*d>b*b: break
            if (d+b)%a==0 and (b*b//d+b)%a==0:
                return x,(d+b)//a,(b*b//d+b)//a, x-n//4
        x+=1
t=time.time(); N=2_000_000; worst=(0,0); cnt=0
for p in primerange(2,N):
    if p%840 in left:
        x,y,z,depth=decompose(p); assert F(1,x)+F(1,y)+F(1,z)==F(4,p); cnt+=1
        if depth>worst[0]: worst=(depth,p)
print(f"primes below {N} in those classes: {cnt}, all decomposed exactly; deepest search: x = n//4 + {worst[0]} at p = {worst[1]}  ({time.time()-t:.1f}s)")
print("example p=1009:",decompose(1009)[:3])
