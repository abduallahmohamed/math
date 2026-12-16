"""Seek one candidate against the extra 3 and 7 hypothesis. Stop at a failed prerequisite."""
from shared_profiles import *
from sympy import primerange
primes=list(primerange(3,200))
def screen(p):
    for r in primes:
        if r>2 and r%4==3 and (p+1)%r==0:return False
        if r%8 in [5,7] and ((p+2)%r==0 or (2*p+1)%r==0):return False
        for q in (3,7):
            if r%q and pow(r,q//2,q)!=1 and ((p+q)%r==0 or (q*p+1)%r==0):return False
    return True
def seek():
    assert screen(56561137921) and not screen(73)
    for j in range(60000):
        for a in base:
            p=a+S*j
            if not screen(p) or not isprime(p):continue
            if not all(r==2 or r%4==1 for r in ff(p+1)):continue
            if not all(r%8 in [1,3] for k in (p+2,2*p+1) for r in ff(k)):continue
            if not all(all(pow(r,q//2,q)==1 for r in ff(w)) for q in (3,7) for w,t in sides(p,q)):continue
            if not any((p+f)%(4*t*(t+1))==0 and f<p for t in range(2,45) for b,k in [(t,t+1),(t+1,t)] for f in divs(p*b+k)):
                print(p,j,a,[list(direct(p,q)) for q in (3,7,11,15)],flush=True)
                return
    print('inconclusive')
if __name__=='__main__':seek()
