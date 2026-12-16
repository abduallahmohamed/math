"""Check the common-period necessary inequality, only on M. Uses signed factor support."""
from collections import Counter
from math import prod
from retained_prime import cert,divs
from shared13 import ff
from pair_bound import paired
from opposite_first import hit

def signed(L,q):
    S={1}
    for v in L:S={x*y%q for x in S for y in (1,v%q,pow(v,-1,q))}
    return S

def test(p,q):
    r=ff(q)[0]
    assert q%4==3 and set(ff(q))=={r}
    h=q//r*((r-1)//2)
    M=(p*q+1)//4
    F=ff(M)
    S=signed(F,q)
    actual=q-1 in S
    P=[v for v in F if pow(v,h,q)==1]
    X=[(-v)%q for v in F if pow(v,h,q)==q-1]
    n=len(X)
    assert (not n%2) and len(P)+n==len(F)
    if not n:
        assert not actual
        return False,False,{}
    B=signed(P,q)
    verdict={}
    for d in divs(h):
        if d==1:continue
        k=h//d
        Y=[pow(x,k,q) for x in X]
        T={pow(y,k,q) for y in B}
        b=len(T)
        c=max(Counter(min(y,pow(y,-1,q)) for y in Y).values())
        score=b+n+2*min(n//2,n-c)
        overlap=bool(T.intersection(Y))
        ordinary=(prod(Y)%q)
        # Omitting any single negative leaves a nonzero signed relation to avoid.
        avoid=all(ordinary*pow(y,-1,q)%q not in T for y in Y)
        verdict[d]=(b,n,c,score,overlap,avoid,score<=d and not overlap and avoid)
    if not actual:
        J={x for x in S if all(x*y%q in S for y in S)}
        assert J and all(pow(z,h,q)==1 for z in J)
        d=h//len(J)
        assert verdict[d][-1],(p,q,F,verdict,d)
    return actual,all(not v[-1] for v in verdict.values()),verdict

if __name__=='__main__':
    for p,q in [(12841,11),(193,23),(35401,19),(157321,11),(650488317649,43),(5929517521,27)]:
        cert(p)
        row=test(p,q)
        print('p,q,hit,forced,d:(b,n,c,score,overlap,avoid,passes)',p,q,row)
        assert row[0]==hit((p*q+1)//4,q)
    # Original selected tail, M only. Compare on identical inputs.
    counts=Counter()
    overlap_gains=0
    examples={}
    for line in open('big.check'):
        p=int(line.split()[0])
        for q in (3,7,11,19,23,31,43,47):
            actual,force,verdict=test(p,q)
            old=paired(p,q,2)
            assert not old or actual
            counts[actual,old,force]+=1
            if force and not old and all(v[4] for v in verdict.values()):overlap_gains+=1
            if old!=force:examples.setdefault((old,force),(p,q,verdict))
    print("gains already detected by projected overlap",overlap_gains)
    print('selected controls (hit,old,new)',sorted(counts.items()),'examples',examples)
