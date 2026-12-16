"""Exact per-family residuals with one external prime and one base prime per mixed catalogue."""
import json
from pathlib import Path
from collections import Counter
from math import prod
from mordell_hybrid import L,tables,lookup,C
from families import _crt
from functools import lru_cache
P=(11,13,17,19)
E=(23,31,47,59)
old=json.loads(Path('mordell_residual.json').read_text())
@lru_cache(None)
def restrictions(q,t):
    T=tables(840*q*t)
    return {a:{i:frozenset(j for j in range(1,q) if not lookup(_crt(_crt(a,840,i,t),840*t,j,q),T))
               for i in range(1,t)} for a in C}
def allowed(a,x,q):
    return set.intersection(*(set(restrictions(q,t)[a][x%t]) for t in P))
def calculate():
    out={}
    for a in C:
        D=old[str(a)]
        base=D['baseMiss']
        simple=[r for r in range(1,59) if not lookup(_crt(a,840,r,59),tables(840*59))]
        before=D['combined'][0]*58
        fifth=D['combined'][0]*len(simple)
        count=0
        pins=Counter()
        square=0
        nonsquare=Counter()
        for x in base:
            rows={q:allowed(a,x,q) for q in E}
            for q in E:
                assert rows[q]<=set(simple if q==59 else D['extraMiss'][str(q)])
            k=prod(map(len,rows.values()))
            count+=k
            pins[x%19]+=k
            if all(pow(x,t//2,t)==1 for t in P):
                assert all(all(pow(i,q//2,q)!=1 or i in rows[q] for i in range(1,q)) for q in E)
                square+=prod((q-1)//2 for q in E)
            for t in P:
                if pow(x,t//2,t)!=1:nonsquare[t]+=k
            for q in E:
                if rows[q]:
                    nonsquare[q]+=k//len(rows[q])*sum(pow(i,q//2,q)!=1 for i in rows[q])
        assert square==8197200*29
        assert square<=count<=fifth<=before
        print(a,'old',before,'59',fifth,'mixed',count,'square',square,'non-square by coordinate',dict(sorted(nonsquare.items())),flush=True)
        out[a]={'old':before,'fifth':fifth,'mixed':count,'squares':square,'pin19':dict(sorted(pins.items())),'nonsquare':dict(sorted(nonsquare.items()))}
    return out
if __name__=='__main__':
    out=calculate()
    print('total',sum(t['mixed'] for t in out.values()))
    Path('mixed_six.json').write_text(json.dumps(out,indent=2)+'\n')
