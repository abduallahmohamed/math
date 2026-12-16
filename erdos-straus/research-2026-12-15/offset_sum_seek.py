"""Falsify the complementary condition b+k | p-1 with one prime."""
from math import gcd
from prefix_exit import divs
from sympy import isprime, nextprime
def hit(p,J):
    for v in divs(J):
        for b in range(1,v):
            k=v-b
            if gcd(b,k)>1:continue
            for f in divs(p*b+k):
                if not (p+f)%(4*b*k):return b,k,f
def first():
    from tempfile import TemporaryDirectory
    from subprocess import check_output
    with TemporaryDirectory() as wd:
        exe=wd+'/filter'
        check_output(['cc','-Wno-nullability-completeness','-O3','-std=c11','offset_filter.c','-o',exe])
        options=check_output([exe],text=True).split()
    for L in map(int,options):
        if not isprime(L):continue
        p=24*L+1
        if isprime(p) and not hit(p,24):
            print('p L',p,L)
            return p
    print('inconclusive')
if __name__=='__main__':first()
