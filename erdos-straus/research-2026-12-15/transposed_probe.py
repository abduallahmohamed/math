"""Find the first counterexample within the triple-prime family or stop at 50 million."""
from transposed import orientations,targets
from sympy import primerange
from math import isqrt
def primeset(start,end):
    sieve=bytearray(b'\1')*(end-start)
    for ell in primerange(2,isqrt(120*end+1)+1):
        for k,b in ((1,0),(60,1),(120,1)):
            if k%ell==0:continue
            lo=(-b*pow(k,-1,ell)-start)%ell
            if k*(start+lo)+b==ell:lo+=ell
            if lo<len(sieve):sieve[lo::ell]=bytes((len(sieve)-1-lo)//ell+1)
    i=sieve.find(1)
    while i>=0:
        yield start+i
        i=sieve.find(1,i+1)

if __name__=='__main__':
    conditions=list(orientations(60))
    used=0
    for start in range(10001,50000000,1000000):
        for r in primeset(start,min(start+1000000,50000000)):
            used+=1
            p=120*r+1
            if not any(next(targets(p,A,C),None) for A,C in conditions):
                print('candidate',r,p,'triple primes checked',used)
                quit()
    print('no candidate',used)
