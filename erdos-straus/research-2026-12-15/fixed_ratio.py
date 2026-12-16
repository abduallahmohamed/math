"""Exact F2 enumeration by the smallest of a, q and C for prescribed A."""
from collections import Counter
from math import gcd
from sympy import isprime,primerange,divisors
from mutual_cube import bound
from inverse_lifts import check,by_product

def at_index(p,A,k):
    if gcd(k,A)!=1:return
    if (p+k)%(4*A)==0:
        M=(p+k)//(4*A)
        for C in divisors(M):
            if gcd(C,A)!=1 or (A*p+C)%k:continue
            B=(A*p+C)//k
            if B>=A:yield 'a',((A+B)//C,A,B,C,M//C)
    if (p*k+1)%(4*A)==0:
        M=(p*k+1)//(4*A)
        for B in divisors(M):
            if B>=A and gcd(A,B)==1 and (A+B)%k==0:
                yield 'q',(k,A,B,(A+B)//k,M//B)
    for a in divisors(A*p+k):
        if (p+a)%(4*A*k):continue
        B=(A*p+k)//a
        if B>=A:yield 'C',((A+B)//k,A,B,k,(p+a)//(4*A*k))

def rows(p,A):
    for k in range(1,bound(A*p)+1):
        for axis,row in at_index(p,A,k):
            yield k,axis,row

def first(p,AA=(1,2,3)):
    caps={A:bound(A*p) for A in AA}
    for k in range(1,max(caps.values())+1):
        for A in AA:
            if k>caps[A]:continue
            for axis,row in at_index(p,A,k):
                return k,axis,row

def envelope(k,A):
    s=1 if A==1 else 2
    return k**3+s*k*k-(A+1)*k-s

if __name__=='__main__':
    counts=Counter(); only={}; n=0
    for p in primerange(73,2200):
        if p%24!=1:continue
        n+=1
        ref={r for r in by_product(p) if r[1]<=3 and gcd(r[1],r[2])==1}
        seen={}
        for A in (1,2,3):
            for k,axis,r in rows(p,A):
                check(p,*r)
                q,A,B,C,D=r
                a=4*A*C*D-p
                m=min(a,q,C)
                assert m**3<A*p and envelope(m,A)<=A*p
                assert k=={'a':a,'q':q,'C':C}[axis]
                seen.setdefault(r,set()).add(axis)
        assert set(seen)==ref
        for r,S in seen.items():
            counts[tuple(sorted(S))]+=1
            if len(S)==1:only.setdefault((r[1],next(iter(S))),(p,r))
    assert len(only)==9
    print(n,'primes',sum(counts.values()),'primitive rows',sorted(counts.items()))
    for tag,value in sorted(only.items()):print('unique axis',tag,value)
    for A,k,p in [(1,263,18260089),(2,23,6577),(3,359,15508201)]:
        assert isprime(p) and p%24==1 and bound(A*p)==k and A*p==envelope(k,A)
        R={r for axis,r in at_index(p,A,k) if r[0]==4*A*r[3]*r[4]-p==k}
        assert len(R)==1
        check(p,*next(iter(R)))
        print('sharp',p,k,sorted(R))
    # Test the fixed residue for B, including the noninvertible case at 2.
    failed=[]
    for p in primerange(73,2200):
        if p%24!=1:continue
        for A in (1,2,3):
            for C in range(1,bound(A*p)+1):
                if gcd(A,C)!=1:continue
                W=A*p+C
                expected={r[2] for tag,r in at_index(p,A,C) if tag=='C'}
                mod=4*A*C
                residue={B for B in divisors(W) if B>=A and (B+A+C)%mod==0}
                actual={B for B in residue if W//B%4==3}
                assert actual==expected
                if A*C%2:
                    power=W&-W
                    odd=W//power
                    reduced={power*b for b in divisors(odd) if power*b>=A
                             and (b+odd)%4==0 and (power*b+A+C)%(A*C)==0}
                else:reduced=residue
                assert reduced==expected
                failed.extend((p,A,C,B,W//B) for B in sorted(residue-actual))
    assert failed[0]==(73,1,1,2,37)
    print('false rows if mod 4 dropped',len(failed),'first',failed[0])
