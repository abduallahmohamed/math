"""Exact controls for the small-c implication and the two failed minimizations."""
from inverse_lifts import data,neg,recover,pairs,by_product,isprime,primerange,divisors
from math import gcd
from collections import Counter
from sympy import jacobi_symbol

def minimum(p):
    assert isprime(p) and p%24==1
    best=None
    for u in range(4,840,4):
        a,b,c,K,J=data(p,u)
        for A in divisors(u//4):
            for q in divisors(u*A+1):
                if q%4!=3 or (p*q+1)%u:continue
                aa=(u*A+1)//q
                assert (aa-a)%u==(q-b)%u==0
                if best is None:best=(u,A,aa,q,c)
                if aa<u and q<u:
                    print(p,'first',best,'first least',(u,A,aa,q))
                    return best,u
    raise AssertionError

def shifts(p,cut):
    assert isprime(p) and p%24==1
    for q in range(3,cut+1,4):
        for A,B,C,D in pairs(p,q,2):
            if A<=B:yield q,A,B,C,D

def least(row):
    q,A,B,C,D=row
    return any(x<q<4*x*D for x in (A,B))

if __name__=='__main__':
    assert minimum(1087561)==((676,13,799,11,2),808)
    assert minimum(971401)==((676,13,11,799,2),836)
    for p,q in [(80737,19),(1033,483)]:
        S=[r for r in shifts(p,q) if r[0]==q]
        assert len(S)==1 and not least(S[0])
        print(p,'only at this shift',S)
    S=list(shifts(2415658249,47))
    assert [r[0] for r in S]==[35,35,47,47,47]
    assert [least(r) for r in S]==[False,False,True,True,True]
    print('2415658249',S)
    cnt=Counter()
    for p in primerange(73,1100):
        if p%24!=1:continue
        expected={r for r in by_product(p) if r[1]<=3 and gcd(r[1],r[2])==1}
        found=set()
        for u in range(4,2*p,4):
            a,b,c,K,J=data(p,u)
            assert int(jacobi_symbol(c,a))==(1 if neg(p,u) else -1)
            if c>3 or not neg(p,u):continue
            cnt[c]+=1
            q,A,B,C,D=recover(p,u)
            found.add((q,min(A,B),max(A,B),C,D))
        assert found==expected
    print('negative small c',sorted(cnt.items()))
    assert set(cnt)=={1,2,3}
    for p,u in [(97,52),(769,260),(97,40)]:
        assert neg(p,u)
        print(p,u,data(p,u),recover(p,u))
    assert data(97,40)[2]==4 and recover(97,40) is None
    for p,u in [(97,40),(2113,52)]:
        a,b,c,K,J=data(p,u)
        assert isprime(p) and neg(p,u) and c==4 and recover(p,u) is None
        assert isprime(a) and isprime(b)
        hits=[(q,f) for q in sorted({a,b}) for f in (1,2,6) if any(pairs(p,q,f))]
        print(p,u,(a,b,c,K,J),'preserved shifts',hits)
        assert bool(hits)==(p==97)
    from minus_obstruction import parts
    for p,u in [(2113,52),(2521,508),(2521,844)]:
        a,b,c,K,J=data(p,u)
        assert c==4 and neg(p,u) and recover(p,u) is None
        S=sorted(parts(p,u))
        H=[(k,v) for k in S for T in (p+k,k*p+1) for v in divisors(T)
           if (v+1)%k==0 and neg(p,v)]
        Q=[(q,f) for q in S if q%4==3 for f in (1,2,6) if any(pairs(p,q,f))]
        print('continuant indices',p,u,S,'divisor hits',H,'shift hits',Q)
        assert bool(H)==(p==2113)
        if u==508:assert Q==[(27,2)]
        if u==844:assert not Q
