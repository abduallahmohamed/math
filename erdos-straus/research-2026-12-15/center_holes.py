"""Necessary two-center bounds for an M miss. Exact controls, no search for p."""
from itertools import combinations
from common_prime import test,signed,ff,cert,divs,hit,Counter
from monotone_seed import check

def centers(p,q):
    cert(p)
    assert p%24==1
    actual,old,verdict=test(p,q)
    M=(p*q+1)//4
    assert actual==hit(M,q)
    F=ff(M)
    K={x*x%q for x in range(1,q) if x%ff(q)[0]}
    P=[r for r in F if r%q in K]
    X=[-r%q for r in F if r%q not in K]
    if not X:
        assert not actual
        return False
    margins={}
    for d,row in verdict.items():
        if not row[-1]:continue
        k=len(K)//d
        B=signed([pow(r,k,q) for r in P],q)
        D={pow(v,k,q) for v in K}-B
        Y=[pow(v,k,q) for v in X]
        assert len(D)==d-len(B)
        tests=[]
        for i,j in combinations(range(len(Y)),2):
            x,y=Y[i],Y[j]
            U=[x,y,pow(x,-1,q),pow(y,-1,q)]
            T=sorted(v for v in D|B if all(v*w%q in D for w in U))
            rest=[min(v,pow(v,-1,q)) for a,v in enumerate(Y) if a not in (i,j)]
            c=max(Counter(rest).values(),default=0)
            m=len(rest)
            need=1+m+2*min(m//2,m-c)
            tests.append((len(T)-need,x,y,T,need))
        margins[d]=min(tests)
    forced=all(t[0]<0 for t in margins.values())
    if not actual:
        S=signed(F,q)
        J={x for x in K if all(x*y%q in S for y in S)}
        assert margins[len(K)//len(J)][0]>=0
    assert (not forced or actual) and (not old or forced)
    print('p q hit old new d:(margin,x,y,available,required)',p,q,actual,old,forced,margins)
    if forced and not old:
        h=next(h for h in sorted(divs(M*M)) if (4*h+1)%q==0)
        f=(4*h+1)//q
        assert 0<f<p
        print('f H denominators',f,h,check(p,f,q))
    return forced and not old

if __name__=='__main__':
    for p,q in [(12841,11),(193,23),(35401,19),(71233,11),(650488317649,43),
                (5929517521,27),(27420121,27),(1433771161,27),(55575034321,27),(2415658249,27)]:
        centers(p,q)
    assert centers(2977252817977,43)
