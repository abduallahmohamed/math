"""Certify the exact set of possible joint labels without relying on the sieve."""
from itertools import combinations
from math import gcd, prod
from joint23 import D, factors, pairs, chi, enumerate_hit
from promotion import lucas

def audit(p):
    assert p>23 and p%24==1
    lucas(p)
    W={};mask=0
    for i,(_,_,q,_) in D.items():
        f=6 if i[0]=='N' else 2
        w=W[i]=(p+q)//4 if f==6 else (q*p+1)//4
        ff=factors(w)
        assert prod(ff)==w
        for r in set(ff):lucas(r)
        assert not enumerate_hit(p,q,f)
        if q in (11,23):
            if any(chi(r,q)<0 for r in ff):
                x=list(factors(w//((q+1)//4)))+([pow(p,-1,q)] if f==6 else [])
                assert sorted(r%q for r in x if r%q!=1)==list(pairs[q])
                mask+=1<<['N11','M11','N23','M23'].index(i)
    joint=[(i,j,r) for i,j in combinations(W,2) for r in set(factors(gcd(W[i],W[j])))
           if pow(r,(p-1)//2,p)==p-1]
    if not joint:return mask
    [(i,j,r)]=joint
    assert r==13 and gcd(W[i],W[j])%169 and p%5==1
    orient=[('N11','M19'),('M11','N19')].index((i,j))
    x=list(factors(W[j]//5))+([pow(p,-1,19)] if j=='N19' else [])
    sig=sorted(r%19 for r in x if r%19!=1)
    k=[[3,13],[9,13,13],[3,3,13,13]].index(sig)
    return mask+16*(1+3*orient+k)

if __name__=='__main__':
    target={m+16*h for m in range(16) for h in range(7) if h==0 or m&(1 if h<=3 else 2)}
    seen=set()
    with open('masks.out') as fp:
        for line in fp:
            label,p,_,_,_=map(int,line.split())
            assert label not in seen and audit(p)==label,(label,p)
            seen.add(label)
            print(label,p,'certified')
    assert target==seen and len(seen)==64
    assert enumerate_hit(73,3,6) or enumerate_hit(73,3,2)
    print('64 joint labels; 768 direct branch checks; positive control recovered')
