"""Test whether a deep row can always be replaced inside its own component."""
from centered13 import center,divs,witness
from anchor25 import check,ff

def verify(p,A,C,d,expected,depth):
    row,_=witness(p,A,C,d,2)
    _,a,b,c,D,Q=row
    assert a<=b and D==13 and center(A,d,Q)==expected
    k=sum(26*min(A%L,(-A)%L)>=L for L in (d,Q))
    assert k==max(0,2-depth)
    path=[A]
    while min(d,Q)<2*A:
        L=min(d,Q)
        A=min(A%L,(-A)%L)
        path.append(A)
        if L==d:Q=(52*A*A+1)//L
        else:d=(52*A*A+1)//L
    assert len(path)==depth+1 and (A,d,Q)==expected
    print('input',p,'row',row,'path',path,'passing labels',k)

def shallow(p,state):
    h,d,Q=state
    assert center(h,d,Q)==state
    result=[]
    for L,N in [(d,(p+d)//52),(Q,(p*Q+1)//52)]:
        xs=divs(N)
        passing=[x for x in xs if (x-h)%L==0 or (x+h)%L==0]
        print('label',L,'product',N,'factors',sorted(ff(N)),'divisors',len(xs),'matches',passing)
        result.extend(passing)
    return result

if __name__=='__main__':
    r=(2,19,11)
    verify(85,2,1,19,r,0)
    verify(41113,774,2,39383,r,2)
    verify(41113,13,62,799,r,1)
    assert 13 in shallow(41113,r)
    p=19753303122001
    check(p)
    verify(p,774,490789683,39383,r,2)
    assert not shallow(p,r)
    s=(211,1007,2299)
    verify(p,1218,311881128,1007,s,1)
    assert 1218 in shallow(p,s)
    # To give a single fixed A,d on the entire lifted arithmetic progression,
    # 52A must divide its step, and 52A must divide the base input plus d.
    from math import lcm
    from anchor25 import M
    for step in [52*774,lcm(52*774,M),lcm(52*774,M,52*1218)]:
        valid=[]
        passed=[]
        for A in divs(step//52):
            for d in divs(52*A*A+1):
                if (p+d)%(52*A):continue
                Q=(52*A*A+1)//d
                valid.append((A,d))
                if any(26*min(A%L,(-A)%L)>=L for L in (d,Q)):
                    passed.append((A,d))
        assert (774,39383) in valid
        if step%(52*1218):assert not passed
        else:assert (1218,1007) in passed
        print('step',step,'heights',len(divs(step//52)),'fixed pairs',len(valid),'shallow pairs',len(passed))
    base=lcm(52*774,M)
    assert step==29*base
    covered=set()
    for A in divs(step//52):
        for d in divs(52*A*A+1):
            Q=(52*A*A+1)//d
            if not any(26*min(A%L,(-A)%L)>=L for L in (d,Q)):continue
            covered.update(i for i in range(29) if (p+base*i+d)%(52*A)==0)
    print('covered offsets modulo 29',sorted(covered),'composite offset',-p*pow(base,-1,29)%29)
    assert covered=={0,8,21} and (p+25*base)%29==0
