"""Can over half the group by itself force an early position? Stop on a prime obstruction."""
from math import gcd,lcm
from sympy import primerange,isprime,n_order
from shared13 import cert
from least43gap import analyze, check
def probe(f,cap):
    target=-pow(4,-1,f)%f
    primes=list(primerange(2,cap+1))
    ords={r:int(n_order(r,f)) for r in range(1,f)}
    def visit(n,D,P,m,j):
        if target in D and len(P)*2>m and n>f//2:
            p=4*n-f
            if p>f and p%24==1 and isprime(p):
                cert(p)
                print('obstruction',p,f,n,m,len(P),D[target],flush=True)
                return p
        for i in range(j,len(primes)):
            r=primes[i]
            if n*r>cap:break
            if r==f:continue
            if f%8==3 and r==2:continue
            if f%3==1 and r==3:continue
            if r==2 and n%2==1 and n>1:continue
            if n==1 and f%8==7 and r!=2:break
            if n in (1,2) and (f%3==2 and r>3):break
            g=lcm(m,ords[r%f])
            if 2*len(P)*(2**((cap//(n*r)).bit_length()))<=g:continue
            E=D.copy()
            for a,b in D.items():
                x=a*r%f;y=x*r%f
                E[x]=max(E.get(x,0),b*r)
                E[y]=max(E.get(y,0),b)
            if E.get(target,0)*8>f:continue
            U=P|{x*r%f for x in P}
            t=visit(n*r,E,U,g,i)
            if t:return t
    return visit(1,{1:1},{1},1,0)
if __name__=='__main__':
    for f in [43,47,59,67,71,79,83,103,127]:
        if probe(f,50000):break
