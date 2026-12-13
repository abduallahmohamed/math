"""depth_big at the sizes where it is really used (up to ~1300 digits), against a direct brute-force search with Python big integers.
Brute force: for s = 2,3,...: every coprime A<=B with A+B=s, every divisor E of s with E = 3 mod 4: is (n+E) divisible by 4AB ?"""
import random, time, numpy as np
from math import gcd
from sympy import primerange, divisors
from depth_big import depth, _mods
random.seed(5)
def brute(n,smax):
    for s in range(2,smax+1):
        Es=[E for E in divisors(s) if E%4==3]
        if not Es: continue
        for A in range(1,s//2+1):
            B=s-A
            if gcd(A,B)!=1: continue
            m=4*A*B
            for E in Es:
                if (n+E)%m==0: return s
    return 0
# 1. limb routine against Python's own big-integer remainder
bad=0
for bits in (64,200,1000,4300):
    n=random.getrandbits(bits)|1; m=np.array([random.randrange(2,8*10**7) for _ in range(20000)],dtype=np.int64)
    bad+=int((_mods(n,m)!=np.array([n%int(x) for x in m])).sum())
print("1. remainder routine vs Python big integers, 80,000 cases up to 4300 bits: mismatches",bad); assert bad==0
# 2. exact depth vs brute force on designed-hard numbers of growing size
t0=time.time(); tested=0; worst=0
for P,k in ((23,40),(97,40),(251,30),(601,12),(1499,5),(2999,3)):
    L=16
    for p in primerange(3,P+1): L*=p
    for _ in range(k):
        n=1+random.randrange(1,10**6)*L; d=depth(n); b=brute(n,d+5 if d else 3000); tested+=1; worst=max(worst,d)
        assert d==b,(P,n%10**12,d,b)
    print(f"   P={P:4} ({len(str(L))+6} digits): {k} numbers agree with brute force  [{time.time()-t0:.0f}s]",flush=True)
print(f"2. depth_big equals brute force on {tested} numbers up to 1281 digits (largest depth checked {worst})")
