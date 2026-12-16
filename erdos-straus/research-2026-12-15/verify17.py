"""Exact progression checks for the two-position obstruction at f=167."""
from twopos17 import lifts
from least43gap import analyze, check
from math import gcd, prod
from itertools import product

def certify(a,L,rule):
    kind,b,n,h=rule
    assert a%24==1 and b%4==3 and L%(4*n)==0
    if kind=='Q':
        assert (a*b+1)%(4*n)==0
        assert n%h==0 and (h+n//h)%b==0 and h*h<2*b
    else:
        assert (a+b)%(4*n)==0 and n*n%h==0
        if kind=='F':
            assert (L//(4*n)*4*h)%b==0 and 8*((a+b)//(4*n))>b
            assert (4*h*((a+b)//(4*n))+1)%b==0
        else:
            assert kind=='H' and (4*h+1)%b==0 and 8*gcd(h,n*n//h)>b
    for p in [a,a+L]:
        if kind=='Q':
            Q=b
            H=h*h*((p*b+1)//(4*n))
            f=(4*H+1)//Q
        else:
            f=b
            H=h*((p+b)//(4*n)) if kind=='F' else h
            Q=(4*H+1)//f
        assert 4*H+1==f*Q
        check(p,f,Q)
        assert analyze(p,f,Q)[4]<2

def profile():
    allowed={i for i in range(1,11) if all((x*i+1)%11 for x in [1,3,17,51]) and all((x*i+3)%11 for x in [1,17])}
    assert allowed=={1,2,4,6}
    cases=[]
    for m in range(5):
        for x in product([2,4,6],repeat=m):
            if tuple(sorted(x))!=x:continue
            residues={prod(r**i for r,i in zip(x,t))%11 for t in product([0,1],repeat=m)}
            if residues<=allowed:
                assert m<4
                if prod(x)%11==2:
                    signed={prod(pow(r,i,11) for r,i in zip((3,17)+x,t))%11 for t in product([-1,0,1],repeat=m+2)}
                    cases.append((x,10 in signed))
    assert cases==[((2,),False),((4,6),True),((2,2,6),True)]
    print('R profile and ordinary exit',cases)

if __name__=='__main__':
    A,L=[7585],7752
    for q in [5,7,3,11,2]:
        rows=[row for a in A for row in lifts(a,L,q)]
        L*=q
        A=[a for a,r in rows if not r]
        for a,r in rows:
            if r:certify(a,L,r)
        print('period',L,'certificates',[(a,*r) for a,r in rows if r],'remaining',A)
    assert (A,L)==([2317681,15341041],17907120)
    profile()
