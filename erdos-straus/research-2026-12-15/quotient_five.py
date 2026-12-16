"""Complete high-multiplicity exceptions for two fixed targets modulo 40."""
from itertools import combinations_with_replacement
from math import gcd,prod
from closure_check import cert,divs,ff,witness
from displaced_route import ratio, hard

G={x for x in range(40) if gcd(x,40)==1}
targets={33,39}
def odd(x):
    return x%5 in (2,3)
def support(xs,free=False):
    R={1}
    for x in xs:
        R={y*pow(x,e,40)%40 for y in R for e in range(4 if free else 2)}
    return R
def profiles():
    alphabet=sorted(x for x in G if odd(x))
    assert len(alphabet)==8
    for m in (4,5,6):
        rows=[]
        for xs in combinations_with_replacement(alphabet,m):
            if prod(xs)%8!=7 or support(xs,True)!=G:continue
            S=support(xs)
            if not S&targets:
                assert 3 in S
                rows.append(xs)
        print('nonresidue count, all profiles after removing 1',m,rows)
        assert len(rows)=={4:2,5:4,6:0}[m]

def closure():
    start=(frozenset({1}),1,0)
    seen={start}
    work=[start]
    possible=[]
    while work:
        S,t,m=work.pop()
        if t%8==7 and 3 in S and support(S,True)==G:
            possible.append((S,t,m))
            assert m<=5 and t!=23
        for x in G:
            R=S|frozenset(y*x%40 for y in S)
            if R&targets:continue
            nxt=(R,t*x%40,min(6,m+int(odd(x))))
            if nxt not in seen:
                seen.add(nxt)
                work.append(nxt)
    assert max(m for S,t,m in possible)==5
    print('closure, states, eligible, maximum',len(seen),len(possible),5)

def real():
    for p in [18553,8859481]:
        cert(p)
        T=2*p+5
        xs=ff(T)
        assert p%24==1 and support(xs,True)==G
        R={d%40 for d in divs(T)}
        assert support(xs)==R and not R&targets
        j=next(d for d in divs(T) if 3<d<T and d%40==3)
        u=(p+T//j)//5
        a,b,K=hard(p,u)
        assert a*j==T and K==5 and not ratio(p,u)
        print('p,U,alpha,beta,J,prime factors,missing',p,u,a,b,j,xs,sorted(G-R))
        if p==8859481:
            assert xs==[7,37,37,43,43] and R==G-targets
            assert sum(map(odd,xs))==5
    # Positive control with full group and at least six nonresidue occurrences.
    p=859369897
    cert(p)
    T=2*p+5
    xs=ff(T)
    assert p%24==1 and support(xs,True)==G and sum(map(odd,xs))>=6
    j=next(d for d in divs(T) if 3<d<T and d%40==3)
    assert hard(p,(p+T//j)//5)[2]==5
    R={d%40 for d in divs(T)}
    assert R&targets
    for x in sorted(R&targets):
        d=next(v for v in divs(T) if v%40==x)
        row=witness(p,5,2,d,1) if x==39 else witness(p,2,5,T//d,2)
        print('positive control',p,xs,x,row)
if __name__=='__main__':
    profiles()
    closure()
    real()
