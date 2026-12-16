"""For the t=-2 witnesses, check the complementary mod-20 obstruction."""
from prefix_exit import cert,divs,ff,check
from itertools import combinations_with_replacement
from math import prod
def verify():
    for p,f in [(1201,39),(5180558176081,308939)]:
        cert(p)
        b,k=5,1;g=2;h=(p+1)//2
        s=(p+f)//20
        assert 4*s*b*k==p+f and (b*h-2)%f==0
        Q=(4*s*b*b+1)//f
        print(p,b,k,g,-2,f,ff(f),Q,check(p,f,Q))
    A={1,3,7,9}
    B={1,11}
    assert {r for r in range(1,20) if r%2 and r%5 and r not in (19,13,17)}==A|B
    assert all(x*y%20 in C for C in (A,B) for x in C for y in C)
    assert {11*r%20 for r in A-{1}}=={13,17,19}
    # finite state closure including identity factors
    seen=set();todo=[(1,frozenset([1]),True,True)]
    while todo:
        v,D,a,b=todo.pop()
        if (v,D,a,b) in seen:continue
        seen.add((v,D,a,b))
        if v==1:assert (not ({13,19}&D))==(a or b)
        for r in [3,7,9,11,13,17,19]:
            todo.append((v*r%20,D|{r*t%20 for t in D},a and r in A,b and r in B))
    print('residue states',len(seen))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    verify()
