"""Exact cube-root test for three restricted shapes of a decomposition."""
from collections import Counter
from math import gcd,isqrt
from sympy import divisors,primerange
from progression import by_product
from dual import pairs

def neg(p,u):
    return pow(u,(p-1)//2,p)==p-1

def bound(p):
    lo,hi=0,1
    while hi**3<=p:hi*=2
    while hi-lo>1:
        t=(hi+lo)//2
        if t**3<=p:lo=t
        else:hi=t
    return lo

def color(k,u):
    # Given k | u+1, and u dividing p+k or kp+1
    if k%4==0 or k%8==7:return True
    if k%8==3:return u%4!=2
    if k%8==2:return u%8 in (5,7)
    if k%8==6:return u%8 in (1,7)
    return u%4==3 or u%8==(6 if k%8==1 else 2)

def canonical(n,v,h):
    return min(n,v),max(n,v),h

def shapes(p,n,v,h):
    assert p==h*n*v-n-v
    if h%4==0:yield 1,n,v,1,h//4
    for i,j in {(n,v),(v,n)}:
        if j%4!=3:continue
        if i%4==0:yield 1,1,h*j-1,h,i//4
        if h%4==3:yield 2,1,i*h-1,i,(h*j-1)//4

def verify(p,T):
    n,v,h=T
    assert gcd(n,v)==1 and min(T)**3<=p
    assert neg(p,n*v)==neg(p,h*n-1)==neg(p,h*v-1)
    J=set(shapes(p,*T))
    assert bool(J)==neg(p,n*v)
    for f,a,b,c,d in J:
        assert (a+b)%c==0 and min(a,b,c,d)>0
        q=(a+b)//c
        assert q%4==3 and 4*a*b*d==(p+q if f==1 else p*q+1)
        X,Y,Z=a*c*d,b*c*d,a*b*d
        x,y,z=(p*X,p*Y,Z) if f==1 else (X,Y,p*Z)
        assert 4*x*y*z==p*(x*y+x*z+y*z)
    return J

def cube(p,check=False):
    for k in range(1,bound(p)+1):
        for branch,W in [('n',p+k),('h',p*k+1)]:
            for u in divisors(W):
                if (u+1)%k:continue
                j=(u+1)//k
                T=canonical(k,W//u,j) if branch=='n' else canonical(j,(W//u+1)//k,k)
                if check:
                    assert color(k,u)==neg(p,u)==bool(verify(p,T)),(p,k,u,T)
                if color(k,u):yield k,branch,u,T

def reference(p):
    V=set()
    for q in range(3,p,4):
        for a,b,c,d in pairs(p,q,1):
            if a>b:continue
            if c==1:V.add(canonical(a,b,4*d))
            if a==1:V.add(canonical(4*d,q,c))
    for q,a,b,c,d in by_product(p):
        if a==1:V.add(canonical(c,4*d*c-p,q))
    return V

def direct_mutual(p):
    for n in range(1,isqrt(p+1)+2):
        for v in divisors(p+n):
            if n<=v and (p+v)%n==0:
                h,r=divmod(p+n+v,n*v)
                assert r==0
                yield n,v,h

def test():
    total=Counter();ex={}
    for p in primerange(73,2100):
        if p%24!=1:continue
        A=set()
        for T in direct_mutual(p):
            J=verify(p,T)
            total[bool(J)]+=1
            if J:A.add(T)
            if J and all(a!=1 for f,a,b,c,d in J):ex.setdefault('extra shape',(p,T,sorted(J)))
        C=list(cube(p,True))
        assert {T for _,_,_,T in C}==A==reference(p)
        for k,j,u,T in C:
            if T[2]**3<=p<T[0]**3:ex.setdefault('h only',(p,k,u,T))
            if T[0]**3<=p<T[2]**3:ex.setdefault('n only',(p,k,u,T))
    print('all triples on small primes',sorted(total.items()),ex)
    assert len(ex)==3
    tally=Counter();control={}
    with open('big.check') as fp:
        for line in fp:
            p=int(line.split()[0])
            hit=next(cube(p),None)
            if not hit:
                print('counterexample',p);break
            k,j,u,T=hit
            assert verify(p,T)
            tally[j]+=1
            control[k]=p,j,u,T
    print('selected controls first branches',sorted(tally.items()),'max k',max(control),control[max(control)])
if __name__=='__main__':test()
