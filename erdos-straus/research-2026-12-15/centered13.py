"""D=13. Verify the centered component obstruction and full-form bridge."""
from math import gcd
from collections import Counter
from row_descent import check,divs,witness,descend

hard=2209982767441
good=1009047299052241

def center(h,d,q):
    h=abs(h)
    assert h and d%52==19 and q%52==11 and d*q==52*h*h+1
    while min(d,q)<2*h:
        L=min(d,q)
        r=min(h%L,(-h)%L)
        assert 0<r<h
        u,t=divmod(52*r*r+1,L)
        assert t==0
        if L==d:q=u
        else:d=u
        h=r
    return h,d,q

def labels(h,L,side,P,depth=0):
    # The current state is centered along the held label L. A final
    # move can create an unrestricted companion, even one above 2P.
    assert 2*h<L and (52*h*h+1)%L==0
    yield h,L,side,depth
    for j in (L-h,L+h):
        while 52*j*j+1<=2*P*L:
            u,r=divmod(52*j*j+1,L)
            assert not r and u>26*j
            yield from labels(j,u,1-side,P,depth+1)
            j+=L

def candidates(h,L,N,P):
    if L<10**7:
        for a in divs(N):
            if a>P:break
            if (a-h)%L==0 or (a+h)%L==0:yield a
    else:
        for b in (h,L-h):
            for a in range(b,P+1,L):
                if N%a==0:yield a

def scan(p,root):
    assert p%52==33
    P=p//26
    counts=Counter()
    rows=set()
    h0,d0,q0=root
    assert center(*root)==root and h0<=P
    for first,s0 in [(d0,0),(q0,1)]:
        for h,L,s,depth in labels(h0,first,s0,P):
            counts[depth]+=1
            N,r=divmod(p*L+1 if s else p+L,52)
            assert not r
            for A in candidates(h,L,N,P):
                other,r=divmod(52*A*A+1,L)
                assert not r
                d,q=(other,L) if s else (L,other)
                if d>p:continue
                C,r=divmod(p+d,52*A)
                if r:continue
                row,_=witness(p,A,C,d,2)
                assert row[-2:]==(13,q) and center(A,d,q)==root
                rows.add(row)
    print('root',root,'held labels per depth',sorted(counts.items()),'total',sum(counts.values()),'rows',sorted(rows))
    return counts,rows

def transform(state,U):
    h,d,q=state
    a,b,c,e=U
    assert abs(a*e-b*c)==1 and b%52==0 and a*a%52==1
    d1=d*a*a+104*h*a*c+52*q*c*c
    h1,r=divmod(d*a*b+52*h*(a*e+b*c)+52*q*c*e,52)
    q1,t=divmod(d*b*b+104*h*b*e+52*q*e*e,52)
    assert not r and not t and d1*q1==52*h1*h1+1 and d1%52==19 and q1%52==11
    return h1,d1,q1

def reduced_forms():
    forms=[]
    for a in range(1,9):
        for b in range(a//2+1):
            c,r=divmod(52+b*b,a)
            if r or c<a or gcd(a,2*b,c)>1:continue
            forms.append((a,b,c))
    assert forms==[(1,0,52),(4,0,13),(7,2,8)]
    assert 6 not in {x*x%13 for x in range(13)}
    print('reduced Gram triples',forms)

def test():
    reduced_forms()
    check(hard)
    check(good)
    start=(2,19,11)
    end=(21,71,323)
    assert center(*start)==start and center(*end)==end
    assert transform(start,(27,416,-5,-77))==end
    k=99764480
    A=k*71+21
    q=(52*A*A+1)//71
    assert transform(end,(1,52*k,0,1))==(A,71,q)
    assert 52*6*A-71==hard
    assert descend(hard,A,6*q-A,6,13,q,k)==(21,71,323,1)
    print('bridge, then solution',witness(hard,A,6,71,2)[0])
    small=[]
    for h in range(1,22):
        for v in divs(52*h*h+1):
            if v%52!=19:continue
            q=(52*h*h+1)//v
            root=center(h,v,q)
            assert root==start or (h,v,q)==end
            small.append((h,v,q))
    print('states through height 21',small)
    # Check a positive solution in the original component.
    k=24286302567
    A=799*k-13
    q=(52*A*A+1)//799
    assert center(A,799,q)==start
    assert witness(good,A,1,799,2)[0]==(2,A,q-A,1,13,q)
    print('original component positive control',good,A,799,q)
    # Smaller positive and negative controls of both branches of the search.
    for p in [3,29]:
        assert list(candidates(2,11,2*9,p))==[2]+([9] if p>=9 else [])
    assert list(candidates(2,10000001,2*9999999,10000001))==[2,9999999]
    p=41548-1475
    counts,H=scan(p,start)
    assert (2,786,(52*786**2+1)//799-786,1,13,(52*786**2+1)//799) in H
    counts,H=scan(hard,start)
    assert [counts[i] for i in range(7)]==[2,60712,132095,98212,28458,2477,31]
    assert sum(counts.values())==321987 and not H

def third_case():
    p=697478334001
    check(p)
    start=(2,19,11)
    end=(441,10679,947)
    assert transform(start,(-339,-728,61,131))==end
    assert transform(end,(-1,0,1752,1))==(1658703,151074311927,947)
    # A separate scan of both label progressions through 947.
    small=[]
    for side in (0,1):
        for L in range(11 if side else 19,948,52):
            N,r=divmod(p*L+1 if side else p+L,52)
            assert not r
            for A in divs(N):
                if (52*A*A+1)%L==0:small.append((side,L,A))
    assert small==[(1,947,1658703),(1,947,7657883)]
    print('all admissible d,Q through 947',small)
    seen=total=0
    for h in range(1,442):
        for d in divs(52*h*h+1):
            q=(52*h*h+1)//d
            if d%52!=19 or min(d,q)<=2*h:continue
            assert center(h,d,q)==(h,d,q)
            counts,hits=scan(p,(h,d,q))
            if h<441:
                assert not hits
                total+=sum(counts.values())
                seen+=1
            elif (h,d,q)==end:
                assert (2,1658703,7657883,9838,13,947) in hits
                assert (seen,total)==(27,518531)
                print('smaller roots excluded,held labels tested',seen,total)
                print('positive row',witness(p,1658703,9838,151074311927,2))
                return
    raise AssertionError('missing positive control')

if __name__=='__main__':
    test()
    third_case()
