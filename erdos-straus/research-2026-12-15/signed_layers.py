"""Pointwise signed-layer certificates and two orientations of a forced divisor."""
from collections import Counter
from math import gcd,prod,isqrt
from pathlib import Path
from anchor25 import cert,ff,divs,witness
from pair_bound import paired,parts,enumerate_hit
from hole_blocks import ratios
from dual import pairs,triple
from sympy import primerange

def layers(q,V):
    counts=Counter(min(x,pow(x,-1,q)) for x in V if x!=1)
    return [sum(v>=i for v in counts.values()) for i in range(1,max(counts.values(),default=0)+1)]

def weight(q,a,b,base):
    assert b and len(b)%2==0
    if q-1 in b:return (q-1)//2
    s=layers(q,a)
    n=layers(q,[(-x)%q for x in b])
    return base+sum(i*(i+1) for i in s)+sum(i*i for i in n)-1

def compare():
    q=47
    cert(q);cert((q-1)//2)
    counts=Counter()
    for line in Path('big.check').read_text().splitlines():
        p=int(line.split()[0]);cert(p)
        for f in (2,6):
            actual=enumerate_hit(p,q,f)
            old=paired(p,q,f)
            a,b,B,J=parts(p,q,f)
            W=(p+q)//4 if f==6 else (q*p+1)//4
            fs=ff(W)
            H=gcd(W,(q+1)//4)
            assert sorted(a+b)==sorted([x%q for x in ff(W//H)]+([pow(p,-1,q)] if f==6 else []))
            new=False
            if b:
                w=max(weight(q,a,b,len(B)),weight(q,a+ff(H),b,1))
                new=w>=(q-1)//2
            assert not (old or new) or actual
            counts[actual,old,new]+=1
            if (p,f)==(386104321,6):
                assert new and not old and w==28 and actual
                print('strict gain',p,'N factors',fs,'negative entries',b,'base',len(B),'score',w)
    assert sum(counts.values())==666 and counts[True,False,True]>0 and counts[False,False,False]>0
    print('47 (actual,paired,layers)',sorted(counts.items()))

def exceptional():
    for p,L in [(821209,34217),(4729,197)]:
        cert(p);cert(L)
        assert p==24*L+1 and L%35==22
    p=821209
    assert [pow(p,q//2,q) for q in (3,7,11,19)]==[1,1,1,18]
    assert all(next(pairs(p,q,f),None) is None for q in range(3,20,4) for f in (1,2,6))
    N=(p+19)//4;M=(19*p+1)//4
    cert(N)
    assert N%19==12 and pow(N,3,19)==18
    print('first negative shift misses',p,19,ff(N),ff(M))
    p=4729
    assert pow(p,23,47)==46 and p%47==29
    assert all(next(pairs(p,47,f),None) is None for f in (1,2,6))
    assert next(pairs(p,11,1),None) or next(pairs(p,11,6),None) or next(pairs(p,11,2),None)
    print('47 misses',p,'N',ff((p+47)//4),'M',ff((47*p+1)//4))

def cover(p,K):
    q=47
    N=(p+q)//4
    assert N%K==0 and pow(p,23,q)==46
    R=N//K;B=ratios(K,q)
    if -p%q in B:
        x,y=B[-p%q]
        triple(p,6,(y,N//(x*y),q))
        return 'F6'
    if -R%q in B:
        x,y=B[-R%q]
        triple(p,1,(x,y*R,q))
        return 'F1'
    if p%47==30:
        witness(p,4,3,47,1)
        return 'dual30'
    if p%47 in (20,40,26):
        A,d={20:(1,27),40:(1,7),26:(28,1431)}[p%47]
        assert (p+d)%(4*A*47)==0
        row,_=witness(p,A,(p+d)//(4*A*47),d,2)
        assert row[-2]==47
        return 'D47_'+str(p%47)
    return 'left'

def classes():
    sq={x*x%47 for x in range(1,47)}
    for K,want in [(6,[5,10,13,19,20,26,29,30,33,38,40]),(18,[30,40]),(42,[])]:
        B=set(ratios(K,47));J=12*pow(K,-1,47)%47
        assert B<=sq
        left=sorted(-pow(v,-1,47)%47 for v in sq-B-{J*x%47 for x in B})
        assert left==want
        print('K',K,'size',len(B),'remaining p residues before dual rows',left)
    # Exact congruence representatives. Primality is unnecessary for these identities.
    totals=Counter()
    for L in range(1,210*47+1):
        if gcd(L,210)!=1 or L%35 not in (12,22):continue
        p=24*L+1
        if pow(p,23,47)!=46:continue
        K=42 if L%7==5 else 18 if L%3==1 else 6
        label=cover(p,K)
        assert (label=='left')==(L%210==197 and p%47 in (5,10,13,19,29,33,38))
        totals[L%210,label]+=1
    assert sum(totals.values())==92
    print('92 refined classes',sorted(totals.items()))

def catalog():
    for L in (47,127,187,197):
        full=[]
        for q in primerange(11,1200):
            if q%4!=3:continue
            h=(q+1)//4
            K=gcd(6*L+h,1260)
            assert gcd(K,q)==1
            H={i*i%q for i in range(1,q)}
            B=set(ratios(K,q))
            J=pow(4*K,-1,q)
            left=H-B-{b*J%q for b in B}
            assert B<=H and J in H
            if left:
                assert left-set(ratios(h,q))
                continue
            full.append((q,K))
            # Check both reconstructions in all target residues, with a positive p.
            for i in range(q):
                p=24*(L+210*i)+1
                if -p%q not in H:continue
                N=(p+q)//4
                assert N%K==0
                R=N//K
                if -p%q in B:
                    x,y=ratios(K,q)[-p%q]
                    triple(p,6,(y,N//(x*y),q))
                else:
                    x,y=ratios(K,q)[-R%q]
                    triple(p,1,(x,y*R,q))
        wanted={47:[11,23,31,47,71],127:[11,23,31,71],
                187:[11,23,31,47,71],197:[11,23,31,59,71,311]}
        assert [q for q,K in full]==wanted[L]
        print('L mod 210',L,'full (q,K)',full)
        closure(L,wanted[L])

def closure(a,P):
    # Choose one actual prime pair in each locally closed progression.
    L={47:224686690037,127:3192840757,187:283312173877,197:109390705663037}[a]
    p=24*L+1
    cert(L);cert(p)
    assert L%210==a and all(p%r==(9 if r==23 else 4) for r in P)
    limit=8*225*3**len(P)
    assert limit>1000
    singles=[];added=[]
    def full(q,K,dual):
        h=(q+1)//4
        bound=2*len(divs(K*K))
        if dual:bound+=isqrt(49*h)
        if bound<2*h-1:return False
        B=set(ratios(K,q))
        J=pow(4*K,-1,q)
        C=B|{J*b%q for b in B}
        if dual:C.update(ratios(h,q))
        assert all(pow(x,q//2,q)==1 for x in C)
        return len(C)==q//2
    for q in primerange(11,limit+1):
        if q%4!=3 or q in P:continue
        K=gcd(6*a+(q+1)//4,1260)
        if q<=2701:
            for r in P:
                if -q%r!=1 and pow(-q,r//2,r)==1 and full(q,K*r,False):
                    singles.append((r,-q%r,q))
        W=K*prod(r for r in P if (p+q)%r==0)
        assert W==gcd((p+q)//4,1260*prod(P))
        if full(q,W,True):added.append(q)
    # Check actual targets separately from requiring full coverage.
    negative=[]
    for q in primerange(11,84):
        if q%4!=3 or pow(p,q//2,q)!=q-1:continue
        negative.append(q)
        N=(p+q)//4
        W=gcd(N,1260*prod(P))
        B=ratios(W,q)
        if -p%q in B:
            x,y=B[-p%q]
            z=triple(p,6,(y,N//(x*y),q))
        elif (-(N//W))%q in B:
            x,y=B[(-(N//W))%q]
            z=triple(p,1,(x,y*(N//W),q))
        elif -p%q in ratios((q+1)//4,q):
            A,C=ratios((q+1)//4,q)[-p%q]
            z=witness(p,A,C,q,1)[1]
        else:continue
        assert q=={47:79,127:47,187:43,197:83}[a]
        print('actual target',a,'negative shifts through hit',negative,'W',W,'denominators',z)
        break
    else:raise AssertionError('expected actual target')
    assert singles and not added
    print('one added divisor (r,p%r,q)',sorted(singles))
    print('closed branch',a,'L',L,'p',p,'upper bound',limit,'new shifts',added)


if __name__=='__main__':
    exceptional()
    classes()
    compare()
    catalog()
