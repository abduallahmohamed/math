"""Exact controls for the binary and order-five projection bounds."""
from collections import Counter
from functools import reduce
from itertools import combinations, combinations_with_replacement
from math import gcd, prod
from operator import xor
from closure_check import cert, divs, ff, five, witness
from quotient_trits import solutions, start
from displaced_route import families


def binary(r,n):
    # Normalize some column basis by a change of binary coordinates.
    triples=[sum(1<<i for i in s) for s in combinations(range(n),3)]
    count=fail=0
    for rest in combinations_with_replacement(range(1<<r),n-r):
        cols=tuple(1<<i for i in range(r))+rest
        words=[sum((((v&x).bit_count()&1)<<i) for i,x in enumerate(cols))
               for v in range(1,1<<r)]
        count+=1
        if not any(all((t^w).bit_count()>3 for w in words) for t in triples):
            fail+=1
            assert n==2*r+4 and not reduce(xor,cols)
            assert all(b%2==0 for b in Counter(cols).values())
    print('binary rank,length,normalized lists,no unique triple',r,n,count,fail)


def low(x):
    return (x%8,pow(x,5,11))


def active(x):
    return x%11 not in (1,10)


def closure():
    # Any partial product remains available in the completed list. For a
    # final total of 29, the complements of both targets must also be absent.
    units={x for x in range(88) if gcd(x,88)==1}
    avoid={87,75}|{29*pow(x,-1,88)%88 for x in (87,75)}
    assert avoid=={87,75,59,79}
    bad={x:{y for y in units if x*y%88 in avoid} for x in units}
    initial=frozenset({1}),1
    best={initial:0}
    work=[initial]
    while work:
        state=work.pop()
        R,t=state
        for x in units:
            if bad[x]&R:continue
            nxt=R|frozenset(y*x%88 for y in R),t*x%88
            m=min(10,best[state]+active(x))
            if m>best.get(nxt,-1):
                best[nxt]=m
                work.append(nxt)
    final=[m for (R,t),m in best.items() if t==29 and any(low(x)==low(87) for x in R)]
    print('K11 states,attainable final states,max active',len(best),len(final),max(final))
    assert max(final)==9


def eleven(p,n,hit):
    cert(p)
    assert p%82162080==4436881
    T=2*p+11
    F=ff(T)
    assert sum(active(x) for x in F)==n and T%88==29
    u=start(p,11,1081573)
    S={x%88 for x in divs(T)}
    assert any(low(x)==low(87) for x in S)
    R=list(solutions(p,11))
    assert bool(R)==bool(S&{75,87})==hit
    print('K11 p,U,primes,m,87-fiber',p,u,F,n,sorted(x for x in S if low(x)==low(87)))
    if R:print('exact row',R[0][0])
    else:assert families(p,3)=={2}


def blocked():
    p=2209982767441
    five(p)
    assert p%82162080==69301681
    assert not any(next(solutions(p,k),None) for k in range(3,29,2))
    T=2*p+11
    F=ff(T)
    assert F==[88321,50044333] and all(x%4==1 for x in F)
    u=start(p,11,50044333)
    assert all(pow(x,p//2,p)==p-1 for x in F)
    assert not any(low(d)==low(87) for d in divs(T))
    print('five misses, odd K=3..27 miss, p,U,11-factors',p,u,F)
    print('first later quotient solution',next(solutions(p,29)))


def blocks(F):
    # Each retained group is a disjoint choice of prime occurrences.
    even=[];odd=[];spare=[]
    for x in F:
        if x%5 in (1,4):
            if pow(x,4,25)!=1:even.append(x)
        elif pow(x,4,25)!=1:odd.append(x)
        else:spare.append(x)
    count=len(even)+len(odd)//2
    while len(odd)>=3:
        i,j=next((i,j) for i,j in combinations(range(3),2)
                 if pow(odd[i]*odd[j],4,25)!=1)
        even.append(odd.pop(j)*odd.pop(i))
    if len(odd)==2:
        if pow(prod(odd),4,25)!=1:even.append(prod(odd))
        else:even.append(odd[0]*spare[0])
    assert len(even)==count and all(x%5 in (1,4) and pow(x,4,25)!=1 for x in even)
    assert prod(F)%prod(even)==0
    return even


def twentyfive(p):
    cert(p)
    assert p%840==1 and p%13==7
    T=2*p+25
    R=T//39
    assert T==39*R and R%40==13
    assert pow(39,5,200)==199 and 9*13**3%200==173
    B=blocks(ff(R))
    H={1}
    S={1}
    for x in B:
        H|={h*x%40 for h in H}
        S|={h*x%200 for h in S}
    r=len(H).bit_length()-1
    assert 2**r==len(H) and 0<=r<=3
    avoid={x for x in range(200) if gcd(x,200)==1 and
           any(a*y%200 in (199,173) for a in (1,3,13,39)
               for y in (x,R*pow(x,-1,200)))}
    k=len(set(range(1,200,40))-avoid)
    j=(R%200-13)//40
    assert (p%100,R%200)==((41,21,1,81,61)[j],13+40*j)
    if j<3:
        assert k==j+1 and 1 not in avoid
        pencil=k if r==0 else 2*r+2*k-1-int(prod(B)%40!=1)
        if len(B)>=pencil:assert S&avoid
        if len(B)>=6+2*j:assert S&avoid
    else:assert 1 in avoid
    m=sum(pow(x,4,25)!=1 for x in ff(R))
    hit=bool(list(solutions(p,25)))
    assert hit==any(d%200 in avoid for d in divs(R))
    if j>=3 or m>=10+4*j:assert hit
    for d in divs(R):
        if d%200==41:witness(p,25,2,39*d,1)
        if d%200==121:witness(p,2,25,T//(13*d),2)
    print('K25 p,R mod200,factors,active,blocks,rank,hit',p,R%200,ff(R),m,B,r,hit)
    return hit


if __name__=='__main__':
    for r in range(1,4):
        for n in (2*r+4,2*r+5):binary(r,n)
    closure()
    eleven(7280920315750690156761926161,9,False)
    eleven(8950825260173881831812137521,10,True)
    blocked()
    assert not twentyfive(2209982767441)
    assert twentyfive(1251615146334001)
    for i,p in enumerate((144278645487010226641,5619054546158170990321,
                          90083888194339231945201)):
        assert p%82162080==5397841 and not twentyfive(p)
        R=(2*p+25)//39
        assert R%200==13+40*i and len(blocks(ff(R)))==5+2*i
        assert sum(pow(x,4,25)!=1 for x in ff(R))==9+4*i
        a,b=[(5,3634163),(1,1289795),(1,813541)][i]
        assert (p+19)%(4*a*b)==0 and (a+b)%19==0
        print('early F1 at shift 19, a,b',a,b)
    # Positive and negative pair controls, including opposite fifth coordinates.
    for xs in ([3,13,3],[3,13,7],[3,17,7],[3,3,3,3,13]):
        print('pair controls',xs,blocks(xs))
