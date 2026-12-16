"""Exact cost of allowing another prime base before one two-part split."""
from hole_blocks import *
from itertools import combinations
from math import lcm
from recurrence import modulus

@lru_cache(65536)
def factors(n):
    return tuple((int(r),int(r)**int(e)) for r,e in sorted(factorint(n).items()))

def budget(C,q,F):
    # Minimize the number of distinct bases in any one of the three parts.
    # Cancel the first two parts, then remove square factors of the third for its minimum.
    best=None
    for a in divisors(C):
        for b in divisors(C//a):
            if gcd(a,b)!=1 or a*pow(b,-1,q)%q not in F:continue
            c=C//(a*b)
            cost=min(len(factors(a)),len(factors(b)),sum(e%2 for e in factorint(c).values()))
            if best is None or cost<best[0]:
                best=cost,int(a),int(b),int(c)
                if cost==0:return best
    return best

def direct(p,q,f,V,H,C,j):
    # Independent search for the first admissible set of extra primes.
    for i in range(j+1):
        for S in combinations(factors(C),i):
            J=prod(v for r,v in S)
            U=C//J
            F=forbidden(q,H*J,goals(q,V,f))
            for d in divisors(U):
                if d*d>U:break
                hit=cut(U,q,F,d)
                if hit:
                    check(p,q,f,V,*hit)
                    return i

@lru_cache(None)
def bound(K,j):
    m=j+1
    R=list(primerange((K+1)//4+1,500))
    assert len(R)>=2*m
    return prod(R[:m])*prod(R[:2*m])

def lucas(n):
    # Certify the complete factorization of n-1 recursively, then its group orders.
    if n<10000:
        assert n>=2 and all(n%k for k in range(2,isqrt(n)+1))
        return
    parts=factorint(n-1)
    assert prod(r**e for r,e in parts.items())==n-1
    for r in parts:
        lucas(int(r))
        assert any(pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//r,n)-1,n)==1 for a in range(2,200))

def control_two():
    q=1051
    R=[371857,471161,396119,488051,453451,303859]
    C=prod(R)
    p=4*C-q
    for n in [p,q,*R]:lucas(n)
    assert p%24==1 and min(R)>q*q//4
    assert blocks(p,q,6,q,True)==(C,1,1,C)
    F=forbidden(q,1,goals(q,C,6))
    ans=budget(C,q,F)
    assert ans and ans[0]==2 and direct(p,q,6,C,1,C,2)==2
    assert direct(p,q,6,C,1,C,1) is None
    _,a,b,c=ans
    assert a*b*c==C and (a+b)%q==0
    print('cost two p q a b c',p,q,a,b,c,'triple',triple(p,1,(a,b,q)))

def square_control():
    # Compare both descriptions on arbitrary integer blocks with repeated bases.
    total=diff=0
    for C in (2**2*3*5,2**2*3**2*7,3**2*5*7*11,2**4*3**2*5*7):
        for q in (19,23,31,43,59,71):
            for t in range(1,q):
                F=forbidden(q,1,(t,))
                ans=budget(C,q,F)
                vals=[(min(len(factors(a)),len(factors(b)),len(factors(C//a//b))),a,b)
                      for a in divisors(C) for b in divisors(C//a) if a*pow(b,-1,q)%q in F]
                assert (ans[0] if ans else None)==(min(vals)[0] if vals else None)
                if vals and min(v[0] for v in vals if gcd(v[1],v[2])==1)>ans[0]:diff+=1
                total+=1
    print('repeated-base controls, strict gains from square cancellation',total,diff)
    assert diff>0

def run(P,K,control,unit=True):
    counts=Counter();examples={};seen=Counter()
    for p in P:
        best=100
        for q in range(3,K+1,4):
            for f in (2,6):
                V,B,H,C=blocks(p,q,f,K,unit)
                T=goals(q,V,f)
                F=forbidden(q,H,T)
                assert gcd(C,modulus(q,K))==1
                assert all(r>(K+1)//4 for r,v in factors(C))
                ans=budget(C,q,F)
                if ans is None:
                    counts['miss']+=1
                    if control:assert direct(p,q,f,V,H,C,len(factors(C))) is None
                    continue
                cost,x,y,z=ans
                assert cost==direct(p,q,f,V,H,C,cost)
                if cost:assert C>=bound(K,cost-1)
                if control:
                    R=ratios(V,q)
                    assert any(t in R for t in T)
                best=min(cost,best)
                counts[cost]+=1
                examples.setdefault(cost,(p,q,f,H,C,x,y,z))
        seen[best]+=1
    print('trim',unit,'pairs',len(P)*2*((K+1)//4),'K',K,'branch costs',dict(counts),'per prime (100=miss)',dict(seen))
    print('examples',sorted(examples.items()))
    assert counts['miss'] and counts[0] and counts[1]

if __name__=='__main__':
    for K in (31,55,95,143):
        print('K',K,'lower thresholds',*[bound(K,j) for j in range(3)])
    assert bound(55,2)>(55*10**11+1)//4
    run([p for p in primerange(73,50001) if p%24==1],55,True)
    with open('big.check') as fp:P=[int(l.split()[0]) for l in fp]
    run(P,55,False)
    run(P,55,False,False)
    control_two()
    square_control()
