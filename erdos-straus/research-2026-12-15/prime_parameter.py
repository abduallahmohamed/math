"""Fixed-label D=1 or prime tests, and checks on two transfer mechanisms."""
from itertools import combinations_with_replacement
from math import prod
from sympy import factorint,isprime
from all_axes import scan,reference
from minimum_three import labels
from fixed_d_axes import verify

def exponents(q,W,step):
    U={1}
    for r in W:
        U={x*pow(r,i,q)%q for x in U for i in range(0,3,step)}
    return U

def classify(q,side):
    S=(q+1)//4
    exceptional=[];miss=[];tested=0
    for k in range((q-1)//2-1):
        for R in combinations_with_replacement(range(2,q-1),k):
            for copies in range(3):
                W=[S]+list(R)+[q-1]*copies
                H=prod(W)%q
                if side=='M' and H!=S:continue
                if not any(pow(r,(q-1)//2,q)==q-1 for r in W):continue
                tested+=1
                T={-H%q}
                if side=='N':T.add(-S%q)
                small=exponents(q,W,2)
                for i,r in enumerate(W):
                    small|={r*x%q for x in exponents(q,W[:i]+W[i+1:],2)}
                full=exponents(q,W,1)
                assert small<=full
                if not small&T:
                    if not full&T:miss.append(tuple(W));continue
                    assert (q-1) in W and (-S)%q in T
                    exceptional.append(tuple(W))
    return tested,sorted(exceptional),sorted(miss)

def component(p,seed):
    R=scan(p);assert {f:set(rows) for f,rows in R.items()}==reference(p)
    G={(f,)+row:tuple(m for m,X,Y in labels(p,(f,)+row))
       for f,rows in R.items() for row in rows}
    for f,rows in R.items():
        for row in rows:verify(p,f,row)
    seen={seed}
    while True:
        T={r for r,L in G.items() if seen.intersection(L)}
        U=set().union(*(G[r] for r in T))
        if U<=seen:break
        seen|=U
    return G,T

def transfer(p,q,r):
    M=(p*q+1)//4;S=(q+1)//4
    assert M%(S*r)==0
    s=M//(S*r)
    assert (r+1)%(4*q)==0 and (s+1)%q==0
    out=((4*S*s+1)//q,1,4*S*s,q,(r+1)//(4*q))
    verify(p,1,out)
    return out

if __name__=='__main__':
    for q in (7,11):
        for side in ('M','N'):
            n,ex,miss=classify(q,side)
            print(q,side,n,'only composite D',ex,'full misses',miss)
            if q==7:assert ex==[(2,6,6)] and not miss
            else:
                assert ex==[(3,3,4,10,10),(3,10,10)]
                assert miss==([(3,2,6)] if side=='M' else [(3,2),(3,2,6),(3,6)])
    for p in (2689,3889):
        G,T=component(p,7)
        print(p,'M7',factorint((7*p+1)//4),'all rows',len(G),'connected rows',len(T))
        if p==2689:
            assert len(T)==4 and {r[-1] for r in T}=={26,362}
            for r in sorted(T):print('component',r[0],r[-1],G[r])
            assert any(r[-1]==1 for r in G)
        else:
            assert not {2,41,83}&{r[-1] for r in G}
            out=transfer(p,7,83)
            assert (1,)+out in G
            print('transfer',p,out)
    for r in range(43,1000,44):
        for s in range(10,500,11):
            p=(12*r*s-1)//11
            if p%24==1 and isprime(p):
                print('shift 11 transfer',p,r,s,transfer(p,11,r))
                quit()
    raise AssertionError('no control')
