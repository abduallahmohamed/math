"""Lower bounds for a success not visible from one split, without factoring C."""
from hole_blocks import *
from promotion import bound, budget
from recurrence import modulus
from math import lcm

@lru_cache(1024)
def triples(q,c,F):
    U=admissible(c,q,F)
    return [(x,y,z) for x in U for y in U if x<y and x*pow(y,-1,q)%q in F
            and (z:=c*pow(x*y,-1,q)%q) in U]

def least(q,x,m):
    a=x if x>1 else q+1
    while gcd(a,m)!=1:a+=q
    return a

def threshold(q,A,M):
    cache={}
    def L(x):
        if x not in cache:cache[x]=least(q,x,M)
        return cache[x]
    return min(L(x)*L(y)*L(z) for x,y,z in A)

def test_group(P,K):
    cnt=Counter();mx=0
    for p in P:
        entries=[(q,f,blocks(p,q,f,K,True)) for q in range(3,K+1,4) for f in (2,6)]
        whole=prod(trim(p,q,f)[0] for q,f,_ in entries)
        for q,f,(V,B,H,C) in entries:
            F=forbidden(q,H,goals(q,V,f))
            if cut(C,q,F,1):continue
            key='rough'
            if C>=bound(K,0):
                A=triples(q,C%q,frozenset(F))
                if not A:key='residue'
                else:
                    m=modulus(q,K)*q
                    lo=threshold(q,A,m)
                    if C<lo:key='size'
                    else:
                        others=whole//trim(p,q,f)[0]
                        assert gcd(others,C)==1
                        lo2=threshold(q,A,m*others)
                        assert lo2>=lo
                        if C<lo2:key='neighbor'
                        else:key='open'
            # Only now factor C to label the original branch.
            ans=budget(C,q,F)
            if ans and ans[0]>0:
                assert key=='open'
                tag='hidden'
            elif ans:tag='one split'
            else:tag='no target'
            cnt[tag,key]+=1
    print('primes',len(P),'K',K)
    for key in ('rough','residue','size','neighbor','open'):
        print(key,'no target, one split, hidden',*[cnt[t,key] for t in ('no target','one split','hidden')])
    assert cnt['hidden','open']>0

if __name__=='__main__':
    test_group([p for p in primerange(73,50001) if p%24==1],55)
    with open('big.check') as fp:P=[int(l.split()[0]) for l in fp]
    test_group(P,55)
