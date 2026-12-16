from polynomial_gap import *
from math import gcd
from functools import lru_cache

@lru_cache(None)
def rules(P,S):
    v=next(labels(P,S),None)
    if v:return ('constant',)+v
    return next(templates(P,S),None)

def residual():
    for k,a in rows():
        for r,P in refine31(k,a):
            if not rules(P,31*L):
                yield k+(r,),P

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    S=L*31
    print(S)
    un=list(residual())
    assert len(un)==32 and all(k[2:4]==(2,14) for k,a in un)
    for t in [2,3,5,7,11,23,31]:
        counts=Counter()
        for key,P in un:
            bad=[]
            for j in range(t):
                a=P+j*S
                # A repeated factor 11 cannot survive the N31 test.
                if t==11 and (a+31)%121==0:continue
                if not rules(a,t*S):
                    bad.append(j)
            if not bad:print('closed',key,t,flush=True)
            counts[len(bad)]+=1
        print('prime',t,'remaining children per row',dict(counts),flush=True)
