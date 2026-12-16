"""Exact prefix energy bounds for designated targets and a signed suffix."""
from itertools import combinations,product
from collections import Counter
from fractions import Fraction
from math import gcd,prod
from sympy import jacobi_symbol
from omission import factors,enumerate_hit

def dist(q,L,mode):
    x={1:1}
    for r,a in sorted(Counter(L).items()):
        for _ in range(a if mode=='steps' else 1):
            y=Counter()
            e=1 if mode=='steps' else a
            for t,n in x.items():
                for j in range(-e,e+1):y[t*pow(r,j,q)%q]+=n
            assert sum(v*v for v in y.values())<=(2*e+1)**2*sum(v*v for v in x.values())
            x=y
    return x

def test(p,q,N,detail=False):
    L=factors((p+q)//4 if N else (p*q+1)//4)
    T={q-1}
    if N:T.update({(-p)%q,(-pow(p,-1,q))%q})
    G=[x for x in range(1,q) if gcd(x,q)==1]
    m=len(G)
    sign={x:int(jacobi_symbol(x,q)) for x in G}
    full=dist(q,L,'steps')
    hit=bool(T&set(full))
    assert hit==enumerate_hit(p,q,6 if N else 2)
    results={}
    # Only one prime occurrence reserved at a time. Also use the empty suffix.
    for r in [None]+sorted(set(L)):
        A=list(L)
        if r is not None:A.remove(r)
        B=[r] if r else []
        F={t*u%q for t in T for u in dist(q,B,'steps')}
        for mode in ('steps','block'):
            x=dist(q,A,mode)
            e=sum(v*v for v in x.values());n=sum(x.values())
            for split in [False,True]:
                cert=False;card=False
                for s in ([1,-1] if split else [0]):
                    part=[v for v in G if not s or sign[v]==s]
                    vals=[x[v] for v in part if v in x]
                    b=len(set(part)-F)
                    if sum(vals)**2>b*sum(v*v for v in vals):cert=True
                    if len(vals)>b:card=True
                assert not cert or card
                assert not card or hit
                if cert:results.setdefault((mode,split),(r,len(F),Fraction(e,n*n),len(x)))
    if detail:print('p q N hit, occupation, m, full energy, certificates',p,q,N,hit,len(full),m,Fraction(sum(v*v for v in full.values()),sum(full.values())**2),sorted(results.items()))
    return hit,m,len(full),results

if __name__=='__main__':
    assert sorted(dist(7,[2,2,83],'steps').values())==[3]*3+[6]*3
    for p,q,N in [(1321,7,True),(27420121,743,True),(27420121,743,False),(4038617521,51,False)]:
        test(p,q,N,True)
    wanted={'suffix','block','sign','limit'}
    with open('big.check') as fp:
        for row in fp:
            p,q=map(int,row.split())
            for N in (True,False):
                hit,m,k,R=test(p,q,N)
                if not hit or k==m:continue
                for tag,eligible in [('suffix',('steps',False) in R and R['steps',False][0] is not None),
                                 ('block',('block',False) in R and ('steps',False) not in R),
                                 ('sign',R and all(split for mode,split in R)),
                                 ('limit',not R)]:
                    if tag in wanted and eligible:
                        print(tag);test(p,q,N,True);wanted.remove(tag)
            if not wanted:break
    print('controls not found',sorted(wanted))

def split_barrier():
    p,q=4038617521,51
    W=(q*p+1)//4
    L=factors(W)
    assert L==(31,127,3557,3677) and prod(L)==W
    G={i for i in range(1,q) if gcd(i,q)==1}
    assert G-set(dist(q,L,'steps'))=={35}
    hits=[(prod(r for r,e in zip(L,E) if e==1),prod(r for r,e in zip(L,E) if e==-1))
          for E in product((-1,0,1),repeat=4) if prod(pow(r,e,q) for r,e in zip(L,E))%q==50]
    assert hits and all((a+b)%q==0 and W%(a*b)==0 for a,b in hits)
    print('51 hit ratios',hits)
    for d in (1,2,4,8,16):
        Z={pow(i,d,q) for i in G}
        cells={tuple(sorted({i*j%q for j in Z})) for i in G}
        counts=Counter()
        for b in product(range(3),repeat=4):
            A={prod(pow(r,j,q) for r,j in zip(L,x))%q for x in product(*(range(t+1) for t in b))}
            F={-prod(pow(r,1-j,q) for r,j in zip(L,x))%q for x in product(*(range(3-t) for t in b))}
            assert A&F
            for H in cells:
                counts[len(set(H)&A)+len(F&set(H))-len(H)]+=1
        assert sum(counts.values())==81*len(cells)
        assert (max(counts)>0)==(d==16)
        print('exponent, kernel, splits, cells per split, largest excess',d,sorted(Z),81,len(cells),max(counts))
if __name__=='__main__':split_barrier()
