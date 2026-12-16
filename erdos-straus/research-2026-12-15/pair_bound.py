"""Stronger Kneser test by skipping pairs of nonsquares together."""
from omission import *

def paired(p,q,f):
    a,b,B,J=parts(p,q,f)
    b=sorted((-x)%q for x in b)
    if not b:return False
    if B.intersection(b):return True
    ell=(q-1)//2
    for x in set(b):
        rest=b.copy();rest.remove(x)
        for y in set(rest):
            P=rest.copy();P.remove(y)
            # Pair the most populated inversion classes first. Same pairing for every quotient.
            counts=Counter(min(v,pow(v,-1,q)) for v in P)
            blocks=[{y,pow(y,-1,q)}]
            while counts:
                u=max(counts,key=counts.get);counts[u]-=1
                if not counts[u]:del counts[u]
                v=max(counts,key=lambda r:(r!=u,counts[r]));counts[v]-=1
                if not counts[v]:del counts[v]
                blocks.append({1}|{pow(u,i,q)*pow(v,j,q)%q for i in [-1,1] for j in [-1,1]})
            assert len(blocks)==len(b)//2
            def possible(d):
                k=ell//d
                S={pow(v,k,q) for v in B}
                if pow(x*pow(J,-1,q),k,q) in S:return False
                m=len(S)+2*sum(pow(v,k,q)!=1 for v in a)
                m+=sum(len({pow(v,k,q) for v in E})-1 for E in blocks)
                return m<d
            if not any(possible(d) for d in divisors(ell) if d!=1):return True
    return False

def run_pair(P,Q):
    counts=Counter()
    for p in P:
        for q in Q:
            for f in (2,6):
                hit=enumerate_hit(p,q,f)
                old=rule(p,q,f)=='forced'
                new=paired(p,q,f)
                assert not old or new
                assert not new or hit
                counts['old']+=old;counts['new']+=new;counts['actual']+=hit
                if new and not old:counts[q]+=1
    print('n inputs',len(P),'old new actual',*[counts[k] for k in ['old','new','actual']])
    print('gains by q',[(q,counts[q]) for q in Q if counts[q]])

if __name__=='__main__':
    Q=[q for q in primerange(3,56) if q%4==3]
    run_pair([p for p in primerange(73,50001) if p%24==1],Q)
    with open('big.check') as fp:run_pair([int(l.split()[0]) for l in fp],Q)
