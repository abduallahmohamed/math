"""Find a single candidate for the divisor-offset falsification test."""
from prefix_exit import divs
from math import gcd
from lift_gap import S,base
from sympy import isprime
def seek():
    for i in range(250000):
        for a in base[2:]:
            p=a+i*S
            if not isprime(p) or not isprime((p+1)//2):continue
            if any((p+f)%(4*b*k)==0 and f<p for j in range(1,65) for d in (1,2) if gcd(d,j)==1 for b,k in [(j,j+d),(j+d,j)] for f in divs(p*b+k)):continue
            print('candidate',p,a,i,flush=True)
            return
    print('inconclusive')
if __name__=='__main__':seek()
