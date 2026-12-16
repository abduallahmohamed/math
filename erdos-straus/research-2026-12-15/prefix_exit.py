"""Exact first exits, forced cancellation and the seven upper grid patterns."""
from math import gcd, prod, isqrt
from sympy import isprime
from itertools import product
from monotone_seed import cert, ff, divs, targets, info, check, step
from initial_sweep import path


def forms():
    # Necessary (C,t,z), t=D/r. For m<=4 only residues of A modulo 8C
    # matter after choosing A large enough; m>=5 gives a strict upper bound.
    found = set()
    for c,t,z in product(range(1,8), repeat=3):
        m = c*t*z
        if m>7:
            continue
        for a in range(1,8*c+12):
            u = a*c*t
            b = 1 if u%2 else 2
            q,j = divmod(2*a+z,c)
            if gcd(a,c)>1 or u<=b or j or q%4!=3 or (u-b)*z>=2*b*a:
                continue
            if (4*a*(a+z)*t-1-q)%8:
                continue
            found.add((c,t,z))
    return found


def examples():
    data = [(433,29,7,1,1,1),(3793,127,7,1,2,1),(34057,1109,14,1,1,3),
            (8737,139,10,3,1,1),(56209,941,7,1,4,1),(2617,229,2,1,2,3),
            (8929,761,4,1,1,7)]
    assert forms()=={row[3:] for row in data}
    for p,r,a,c,t,z in data:
        cert(p);cert(r)
        assert p%24==1 and pow(r,p//2,p)==p-1
        q=(2*a+z)//c
        assert p*q+1==4*a*(a+z)*r*t and (2*a+z)%c==0
        u=a*c*t
        d=4*r*u-p
        n,_,h,e,g=info(p,d,q)
        assert 0<d<p and not e and h//g==a and g*g//h==r*t and n//g==c
        b=1 if u%2 else 2
        x=d+4*r*b
        assert x>p and u>b and p<49*r*r+9*r and 5*x<=9*p+2
        print('C t z A p r d Q x',c,t,z,a,p,r,d,q,x,check(p,d,q))


def prefix(p):
    cert(p)
    T=[(d,q) for d,q in targets(p) if d<p]
    P=[]
    for d,q in T:
        n,_,h,e,g=info(p,d,q)
        b=1 if n%2 else 2
        for r in set(ff(g))-{2}:
            x=d+4*r*b
            assert 5*x<=9*p+2
            P.append((x,d,q,r))
    P.sort(reverse=True)
    first=P[0]
    assert first[0]>P[1][0]
    X,d,q,r=first
    n,_,h,_,g=info(p,d,q)
    L=prod(v for v in ff(n) if v>r)
    assert (n//g)%L==0
    costs=[]
    before=0
    tests=0
    # Independent replay of all candidates down to the first successful row.
    table=path(p)
    for x,y in table:
        if x<X:
            break
        for j in sorted(set(ff((p+x)//4))-{2}):
            for b in (1,2):
                label=x-4*j*b
                if not 0<label<p:
                    continue
                N=(p+label)//4
                u=N//j
                big=prod(v for v in ff(N) if v>j)
                before+=x>X
                for k in divs(j*u*u):
                    tests+=x>X
                    Q,rem=divmod(4*j*k+1,label)
                    if rem:
                        continue
                    assert (x,label,Q,j)==first and (u//big)**2*j%k==0
                    prev=(x,y) if b==1 else step(p,(x,y),j,1)
                    slope,res=divmod(prev[1]-Q,4*j)
                    assert not res and step(p,prev,j,slope)==(label,Q)
                    for f in (1,j):
                        if k%f==0 and u*u%(k//f)==0:
                            common=gcd(k//f,u)
                            a,c=k//f//common,u//common
                            assert c%big==0 and u%(a*c)==0
                            costs.append((a*c,a,c))
    print('p hits placements prior rows-with-prime tests first L min(cost,a,c)',
          p,len(T),len(P),before,tests,first,L,min(costs))
    return first,L,min(costs)


def upper(p):
    """All placements above p with a prime r dividing both H and N²/H."""
    out=set()
    def put(d,q,r):
        if not (0<d<p and r>=3 and isprime(r)):
            return
        cert(r)
        n,_,h,e,g=info(p,d,q)
        b=1 if n%2 else 2
        x=d+4*r*b
        if x>p and not e and (g*g//h)%r==0:
            check(p,d,q)
            out.add((x,d,q,r))
    for u in (1,2):
        for k in divs(u*u):
            for d in divs(k*p+u):
                if d%4!=3 or d>=p or (p+d)%(4*u):
                    continue
                r=(p+d)//(4*u)
                q,rem=divmod(4*r*k+1,d)
                if not rem:
                    put(d,q,r)
    for c,t,z in forms():
        limit=(1+isqrt(1+4*z*z*(p+1)//(c*c)))//2
        for q in range(3,limit+1,4):
            a,rem=divmod(c*q-z,2)
            if rem or a<1 or gcd(a,c)>1:
                continue
            r,rem=divmod(p*q+1,4*a*(a+z)*t)
            if rem:
                continue
            put(4*a*c*r*t-p,q,r)
    return out


def validate(p):
    cert(p)
    direct=set()
    all_hits=set()
    placements=set()
    for d,q in targets(p):
        if d>=p:
            continue
        n,_,h,_,g=info(p,d,q)
        all_hits.add((d,q))
        for r in set(ff(g*g//h))-{2}:
            x=d+4*r*(1 if n%2 else 2)
            placements.add((x,d,q,r))
            if x>p:
                direct.add((x,d,q,r))
    assert direct==upper(p)
    top=max([p-2]+[x for x,_,_,_ in upper(p)])
    grid=dict(path(p))
    assert top in grid and top*5<=9*p+2
    seen=set()
    for x,d,q,r in placements:
        assert x<=top
        state=(x,grid[x])
        if x-d==8*r:
            state=step(p,state,r,1)
        t,rem=divmod(state[1]-q,4*r)
        assert not rem and step(p,state,r,t)==(d,q)
        seen.add((d,q))
    assert all_hits==seen
    print('upper menu',p,len(direct),'new start',top,grid[top],'hits',len(seen))


def first_strong(p):
    cert(p)
    rows=[]
    for d,q in targets(p):
        if d>=p:
            continue
        n,_,h,_,g=info(p,d,q)
        A,C,D=h//g,n//g,g*g//h
        r=max(ff(D))
        assert r>2
        x=d+4*r*(1 if n%2 else 2)
        left=prod(i for i in ff(A) if i>r)
        right=prod(i for i in ff(C) if i>r)
        assert gcd(left,right)==1
        assert left*right==prod(i for i in ff(n) if i>r)
        w=n//(r*left*right)
        assert h%(r*left*left)==0 and w*w%(h//(r*left*left))==0
        rows.append((x,d,q,r,A,C,D,left,right))
    mx=max(rows)[0]
    S=sorted(row for row in rows if row[0]==mx)
    assert mx<p and not upper(p)
    print('first strong',p,S)
    return S


def split_check():
    # Check both local choices, then all global candidates before the first hit.
    p,d,r=2281,2059,7
    n=(p+d)//4
    assert n==5*7*31 and d==29*71 and 839<d+4*r<p
    candidates={(j,k):4*r*j*j*k+1 for j in [1,31] for k in divs(5**2)}
    local={v:[a for a,b in candidates.items() if b%v==0] for v in [29,71,d]}
    assert local=={29:[(1,1)],71:[(31,1)],2059:[]}
    print('split obstruction',p,d,local)
    # Positive control for transport using a proper divisor of the original d.
    p,d,h,f=1129,847,19,11
    assert (4*h+1)%d and d%f==0 and (4*h+1)%f==0
    assert (p+d)%(4*h)==0 and (d//f-1)%(4*h)==0
    q=(4*h+1)//f
    check(p,f,q)
    print('transport',p,d,h,f,q)
    p=1201
    cert(p)
    assert not upper(p)
    lifts=[]
    for f,q in targets(p):
        if f>=p:
            continue
        h=(f*q-1)//4
        a=min(i for i in divs(h) if i*i%h==0)
        lifts.append((f*(4*a+1),f,q,a))
    assert len(lifts)==7 and min(lifts)==(1587,23,3,17)
    print('least proper multiple',p,len(lifts),min(lifts))


def additive(p):
    from collections import Counter
    cert(p)
    pairs={(f,q) for f,q in targets(p) if f<p}
    full=set()
    raised=[]
    tight=[]
    for f,q in sorted(pairs):
        h=(f*q-1)//4
        s=prod(i for i,e in Counter(ff(h)).items() if e%2)
        b=isqrt(h//s)
        a=s*b
        B=(p*q+1)//(4*a)
        assert s*b*b==h and 4*a*B==p*q+1 and B>b and (b+B)%q==0
        assert (f+4*a<p)==(B-b>q) and B-b!=q
        assert min(f,q)<=2*a and f%(4*a)==(-p)%(4*a) and q%(4*a)==(-pow(p,-1,4*a))%(4*a)
        if B-b>q:
            full.add((f,q))
            continue
        moves=[t for t in divs(b) if t>1 and (t*t-1)%q==0]
        if not moves:
            assert q!=3
            tight.append((f,q,s,b,B))
        for t in moves:
            u,v=b//t,B*t
            ff2,rem=divmod(4*s*u*u+1,q)
            assert not rem and (ff2,q) in pairs and v-u>q and ff2+4*s*u<p
            raised.append((f,q,s,b,B,t,ff2))
    assert full
    m=(3*p+1)//4
    negative=set(r for r in ff(m) if r%3==2)
    assert bool(negative)==any(q==3 for _,q in pairs)
    for r in negative:
        f=(4*r+1)//3
        assert (f,3) in full and f+4*r<p
        check(p,f,3)
    print('Q=3',p,sorted(negative))
    print('additive',p,len(full),len(pairs),'move',raised[:1],'unmoved',tight[:1])
    return raised,tight


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    examples()
    small={(u,k,q) for u in (3,4,6,8) for k in divs(u*u)
           for b in [1 if u%2 else 2] for q in range(3,2*k//(u-b)+1,4)
           if (u-b)*q<2*k<u*q and any((4*r*(u*q-k)-q-1)%24==0 for r in range(1,24,2))}
    assert small=={(4,8,7),(4,16,15)}
    print('small exceptional triples',sorted(small))
    assert prefix(97)[0]==(175,39,7,17)
    assert prefix(433)[2]==(7,7,1)
    assert prefix(1129)[2]==(24,8,3)
    assert prefix(34537)==((33543,33503,47,5),7,(1134,162,7))

    for p in (73,97,241,433,1129,2617,3793,8737,8929,34057,34537,45481,56209):
        validate(p)
    assert not any(d%4==3 for d in divs(45482))
    assert not any(d%8==7 for v in (45483,90963) for d in divs(v))
    assert upper(45481)=={(49303,37455,31,1481)}

    assert first_strong(1129)==[(847,695,7,19,8,3,19,1,1)]
    assert first_strong(2281)==[(839,735,119,13,29,1,26,29,1)]
    assert first_strong(34537)==[(33543,33503,47,5,162,7,15,1,7)]
    assert first_strong(12577)==[(11023,10983,7,5,62,19,5,31,19)]
    split_check()

    assert (695,7,19,8,13,8,11) in additive(1129)[0]
    assert (23,479,34,9,470) in additive(1201)[1]
    for p in (12577,2281,34537,3049):
        additive(p)
    p=20521
    cert(p)
    assert not upper(p)
    for q in range(3,64,4):
        m=(p*q+1)//4
        pairs=[(s,b,m//(s*b)) for s in divs(m) if len(ff(s))==len(set(ff(s)))
               for b in divs(m//s) if b*b*s<m and (b+m//(s*b))%q==0]
        assert pairs==([] if q<63 else [(5213,1,62)])
    check(p,331,63)
    assert 331+4*5213>p
    print('first Q obstruction',p,q,pairs,331+4*5213)
    check(p,11,95)
    assert 11+4*87<p and (11*95-1)//4==29*3**2
