"""Sieve for one obstruction to retaining any of the four residuals."""
from sympy import primerange,isprime
from sympy.ntheory.modular import crt
from math import gcd
def search():
    x=41; w=4
    for c in [3,4,9,10]:
        a,L=map(int,crt([2453760,x,13],[676921,-pow(71,-1,x),c]))
        a+=L*(2*10**16//L+1)
        forms=[(1,0,1),(1,135,4544),(1,71,384),(1,39,160),(39,1,80),(71,1,48*x),(1,1,2)]
        n=1500000
        values=[]
        for b,k,d in forms:
            assert (a*b+k)%d==0 and L*b%d==0
            values.append(((a*b+k)//d,L*b//d))
        if any(gcd(u,v)>1 for u,v in values):continue
        ok=bytearray(b'\1')*n
        for r in primerange(2,5000):
            for u,v in values:
                if v%r==0:continue
                i=-u*pow(v,-1,r)%r
                ok[i::r]=bytes((n-1-i)//r+1)
        print(c,sum(ok))
        j=ok.find(1)
        while j!=-1:
            if all(isprime(u+j*v) for u,v in values):
                p=a+L*j
                if all((p-d)%f for d,f in [(71,135),(71,4679),(135,419)]):
                    print([u+j*v for u,v in values])
                    return
            j=ok.find(1,j+1)
if __name__=='__main__':search()
