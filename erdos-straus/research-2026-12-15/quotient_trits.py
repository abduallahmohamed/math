"""Replay the simultaneous obstruction and the two binary/ternary bounds."""
from math import gcd
from closure_check import cert, divs, ff, five, witness
from displaced_route import hard, families


def targets(k):
    return {8*k-1, 7*k-2}


def solutions(p,k):
    t=2*p+k
    for d in divs(t):
        if (d+1)%(8*k)==0:
            yield witness(p,k,2,d,1)
        if (d+k+2)%(8*k)==0:
            yield witness(p,2,k,t//d,2)


def start(p,k,j):
    t=2*p+k
    assert t%j==0 and (j+2)%(8*k)==(k if k%4==1 else 5*k)
    u=(p+t//j)//k
    assert hard(p,u)==(t//j,(j+2)//k,k)
    return u


def simultaneous():
    p=1237891006801
    assert p==37109521+15066*82162080
    five(p)
    for k,j in [(3,2269),(5,828297763),(7,119649)]:
        u=start(p,k,j)
        t=2*p+k
        F=ff(t)
        S={x%(8*k) for x in divs(t)}
        H={1}
        for x in F:
            H={y*pow(x,i,8*k)%(8*k) for y in H for i in range(24)}
        assert S<=H and not H&targets(k)
        print('simultaneous p,K,U,J,primes,group',p,k,u,j,F,sorted(H))
    assert all(not list(solutions(p,k)) for k in [3,5,7,9])
    assert next(solutions(p,11))==witness(p,11,2,2287,1)
    assert [q for q in range(3,36,4) if families(p,q)]==[35]
    print('K=11 exit',next(solutions(p,11)))
    print('q=35 exit',witness(p,171,50,4*171*50*40115501-p,2))


def active(k,x):
    return x%k not in (1,k-1)


def low(k,x):
    return (x%8,pow(x,3,7) if k==7 else x%3)


def exercise(k,p,j,m,expected):
    cert(p)
    t=2*p+k
    u=start(p,k,j)
    F=ff(t)
    assert sum(active(k,x) for x in F)==m and p%24==1
    S={d%(8*k) for d in divs(t)}
    assert all(any(low(k,d)==low(k,z) for d in S) for z in targets(k))
    H=list(solutions(p,k))
    assert bool(H)==expected==bool(S&targets(k))
    print('K,p,U,factors,m,hit residues',k,p,u,F,m,sorted(S&targets(k)))
    if H:print('first exact row',H[0])


def closure(k):
    modulus=8*k
    G=[x for x in range(1,modulus) if gcd(x,modulus)==1]
    # Necessary total residues for p=1 mod 24 and p coprime to k.
    allowed={(2*p+k)%modulus for p in range(1,24*modulus,24) if gcd(p,k)==1}
    assert allowed==({1,9,17,25,33,41} if k==7 else {11,35,59})
    initial=(frozenset({1,3}),3,1) if k==7 else (frozenset({1}),1,0)
    seen={initial}
    work=[initial]
    best={}
    cap=7 if k==7 else 8
    while work:
        S,t,m=work.pop()
        if t in allowed and any(low(k,x)==low(k,modulus-1) for x in S):
            best[t]=max(m,best.get(t,-1))
            assert m<cap and (k!=9 or t==11 or m<=5)
        for x in G:
            R=S|frozenset(x*y%modulus for y in S)
            if R&targets(k):continue
            nxt=(R,x*t%modulus,min(cap,m+int(active(k,x))))
            if nxt not in seen:
                seen.add(nxt)
                work.append(nxt)
    assert best==({9:6,17:5,33:4,41:5} if k==7 else {11:7,35:5,59:5})
    print('closure K,state count,max by total',k,len(seen),sorted(best.items()))


def sharp(r):
    # Columns (binary vector, trit). Repeated occurrences are distinct.
    xs=[(1,1)]*4
    for j in range(1,r):
        xs.extend([(2**j,1),(2**j,-1)])
    S={(0,0)}
    for v,t in xs:
        S|={(b^v,(w+t)%3) for b,w in S}
    assert {w for b,w in S if b==1}=={0,1}
    assert len(xs)==2*r+2


if __name__=='__main__':
    simultaneous()
    for r in range(1,6):sharp(r)
    for k in [7,9]:closure(k)
    exercise(7,9136009,425,6,False)
    exercise(7,2373409,425,7,True)
    exercise(9,681057511993,246895,7,False)
    exercise(9,617233,246895,5,False)
    exercise(9,206716201,223,5,False)
    exercise(9,850640832484873,246895,8,True)
