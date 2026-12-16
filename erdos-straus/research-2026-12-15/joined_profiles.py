from math import gcd,lcm
from collections import Counter
from pathlib import Path
from ast import literal_eval
from lift_gap import S,base
from refine_gap import rules
from prefix_exit import ff,divs
from shared13 import reach

step=19*37*93*S
def joins():
    A=[v for row in Path('join_gap.log').read_text().splitlines() if row.startswith('parent') for v,bad in literal_eval(row[row.index('['):]) if not bad]
    B=next(literal_eval(row[row.index('['):]) for row in Path('cross_gap.log').read_text().splitlines() if row.startswith('joint modulus'))
    assert (len(A),len(B))==(162,31)
    for a in A:
        for b in B:
            if a%S!=b%S:continue
            p=a+S*703*((b-a)//S*pow(703,-1,93)%93)
            assert p%(S*703)==a and p%(S*93)==b and gcd(p,step)==1
            yield p

def local(P,S,q,side):
    assert S%q==0 or side=='M'
    v=((P+q) if side=='N' else (P*q+1))//4
    h=gcd(v,S//4)
    f=ff(h)
    t=(v//h)%q
    target=(-P if side=='N' else -1)%q
    return h,f,t,target in reach(q,f+[t])

if __name__=='__main__':
    parents=Counter()
    local_hits={}
    for p in joins():
        parents[p%S]+=1
        for q in (3,7,11,15,19,23,27,31):
            for side in 'NM':
                if local(p,step,q,side)[-1]:local_hits.setdefault(p,(q,side))
    print('joint',step,parents,flush=True)
    print('forced',len(local_hits),Counter(local_hits.values()),flush=True)
    count=Counter()
    for i,p in enumerate(joins()):
        if p not in local_hits and not rules(p,step):
            print('residual',p,p%S,p%19,p%31,p%37,flush=True)
            count[p%S]+=1
    print('residual counts',count)
