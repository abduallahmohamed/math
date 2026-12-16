"""All uniform polynomial pairs on the residual progressions in fixed_gap_classes."""
from math import gcd
from collections import Counter
from fixed_gap_classes import rows,refine31,labels,L,divs,prod
from prefix_exit import check

def templates(P,S):
    for w in divs(S//4):
        Q=-pow(P,-1,4*w)%(4*w)
        if Q>w+1:continue
        for x in divs(w):
            y=w//x
            if x>y:break
            if gcd(x,y)==1 and (x+y)%Q==0:
                yield 'fixed-Q',Q,x,y
    for f in divs(S//4):
        if f%4!=3:continue
        g=gcd((P+f)//4,S//4)
        for x in divs(g):
            for y in divs(g//x):
                if gcd(x,y)==1 and (x*P+y)%f==0:
                    yield 'fixed-f',f,x,y
        for k in divs(g*g):
            if (P*P+4*k)%f==0:
                yield 'quadratic',f,k,0

def apply(p,rule):
    tag,h,x,y=rule
    if tag=='fixed-Q':
        M=(p*h+1)//4
        assert M%(x*y)==0
        H=M*x//y
        f,q=(4*H+1)//h,h
    else:
        N=(p+h)//4
        if tag=='fixed-f':
            assert N%(x*y)==0
            H=N*x//y
        else:
            assert N*N%x==0
            H=N*N//x
        f,q=h,(4*H+1)//h
    assert f*q==4*H+1
    check(p,f,q)
    return f,q

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for S,groups in [(L,[(k,a) for k,a in rows()]),(31*L,[(k+(r,),a) for k,p in rows() for r,a in refine31(k,p)])]:
        stats=Counter()
        for key,P in groups:
            rule=next(labels(P,S),None)
            if rule:
                stats['constant']+=1
                check(P,rule[2],rule[3])
                continue
            T=list(templates(P,S))
            tag=T[0][0] if T else 'open'
            stats[tag]+=1
            for entry in T:
                for j in (0,1,2):
                    apply(P+j*S,entry)
            print(key,P,tag,T[:1])
        print('modulus',S,'progressions',len(groups),dict(stats))
