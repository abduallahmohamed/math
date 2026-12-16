"""Complement and modular inverse tests for negative mutual triples."""
from mutual_cube import bound,canonical,cube,direct_mutual,neg,verify
from sympy import primerange, divisors, factorint,isprime
from collections import Counter
from math import gcd

def inverse_data(p,r):
    assert 1<r<p and neg(p,r)
    a,b=(-p)%r,(-pow(p,-1,r))%r
    K=(p+a)//r;J=pow(r,-1,p)
    c=(a*b-1)//r
    assert r*J==p*b+1 and c==b*K-J and 0<=c<min(a,b)
    assert neg(p,J)
    return a,b,c,K,J

def edge(p,u):
    a,b,c,K,J=inverse_data(p,u)
    if c==0:return canonical(1,K,u+1)
    if c==1:return canonical(a,K,b)
    return None

def lifted(p,r):
    a,b,c,K,J=inverse_data(p,r)
    if c==0:return [('endpoint',edge(p,r))]
    out=[]
    if K%c==0 and not neg(p,c):
        out.append(('lift',canonical(a,K//c,b)))
    if K%a==a-1 and not neg(p,a):
        out.append(('swap',canonical(a,r,(K+1)//a)))
    assert (K%a==a-1)==((c*p-1)%a==0)
    return out

def solve_rows(p):
    V=set()
    for n,v,h in direct_mutual(p):
        if not neg(p,n*v):continue
        # The small label hn-1 is below p except at the n=v=1 nonhit.
        u=h*n-1
        assert 1<u<p
        if min(h,n)==1:
            assert (p+1)%u==0
        else:
            assert edge(p,u)==(n,v,h)
        V.add((n,v,h))
    return V

def audit():
    counts=Counter()
    for p in primerange(73,1500):
        if p%24!=1:continue
        V=solve_rows(p)
        E=set()
        for r in range(2,p):
            if not neg(p,r):continue
            T=edge(p,r)
            if T:
                verify(p,T)
                E.add(T)
            for tag,U in lifted(p,r):
                verify(p,U)
                counts[tag]+=1
        assert E.issubset(V) and bool(E)==bool(V)
        assert all(t in E or min(t)==1 for t in V)
    print('small inverse controls, successful sufficient tests',sorted(counts.items()))

def witness(p):
    assert isprime(p)
    r=next(r for r in primerange(2,1000) if neg(p,r))
    a,b,c,K,J=inverse_data(p,r)
    results=lifted(p,r)
    for _,T in results:verify(p,T)
    print('p, nu,a,b,c, lift/swap',p,r,a,b,c,results)
    if p==55321322281:
        assert isprime(K) and isprime(J)
        k,side,u,T=next(cube(p))
        assert k>max(a,b) and verify(p,T)
        print('K,J and first cube hit',K,J,k,side,u,T,sorted(verify(p,T)))
        W={t for _,_,_,t in cube(p)}
        print('all triples, with either label divisible by nu',len(W),
              sum(any((h*x-1)%r==0 for x in (n,v)) for n,v,h in W))
    if p==4868004216435361:
        assert c==3 and not results and all(p%l==1 for l in primerange(2,43))

if __name__=='__main__':
    audit()
    for p in (601,73,13729,3049,5569,4868004216435361,55321322281):witness(p)
    from mutual_cube import reference
    V={T for _,_,_,T in cube(2521)}
    assert V==reference(2521)=={(2,29,44),(2,87,15)}
    assert next(r for r in primerange(2,50) if neg(2521,r))==11
    assert all((h*x-1)%11!=0 for n,v,h in V for x in (n,v))
    print('no label divisible by 11 at p=2521',sorted(V))

def minus_cf(p,u):
    digits=[]
    while u:
        v=(p+u-1)//u
        digits.append(v)
        p,u=u,v*u-p
    return digits

if __name__=='__main__':
    totals=Counter()
    for p in primerange(73,1500):
        if p%24!=1:continue
        for u in range(2,p):
            if not neg(p,u):continue
            B=minus_cf(p,u)
            assert min(B)>=2
            a,b,c,K,J=inverse_data(p,u)
            assert (len(B)<=3)==(c<=1)
            if c==0:assert B==[K,u]
            if c==1:assert B==[K,b,a]
            if len(B)<=3:totals[len(B)]+=1
    assert totals[2] and totals[3]
    print('negative expansions through 3 digits',sorted(totals.items()))
    print('negative expansion for 259',minus_cf(55321322281,259))
