"""One finite falsification test. Require both early 3 rows to miss as well."""
from sympy import primerange,isprime
from sympy.ntheory.modular import crt
from math import gcd
F=[(1,0,1),(1,135,4544),(1,71,384),(1,39,160),(39,1,80),(71,1,48*41),(1,1,2),(1,3,4),(3,1,4)]
A,L=map(int,crt([2453760,13,41,7,11,17,19,23],[676921,3,-pow(71,-1,41),1,1,4,1,1]))
values=[((A*n+k)//d,L*n//d) for n,k,d in F]
assert all(gcd(u,v)==1 for u,v in values)
sieve=[(r,{-u*pow(v,-1,r)%r for u,v in values if v%r}) for r in primerange(2,5000)]
def search():
    n=3000000
    for b in range(20):
        ok=bytearray(b'\1')*n
        for r,S in sieve:
            for t in S:
                i=(t-n*b)%r
                ok[i::r]=bytes((n-1-i)//r+1)
        j=ok.find(1)
        while j!=-1:
            k=b*n+j
            if all(isprime(u+k*v) for u,v in values):
                p=A+L*k
                if all((p-d)%f for d,f in [(71,135),(71,4679),(135,419)]):
                    print(k,[u+k*v for u,v in values])
                    return
            j=ok.find(1,j+1)
    print('No control located in prescribed test')
if __name__=='__main__':search()
