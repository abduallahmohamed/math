"""Exact controls for the retained odd part of a defect-two modulus."""
from math import gcd, isqrt
from collections import Counter
from closure_check import cert, divs, witness
from inverse_lifts import data
from mutual_inverse import neg, inverse_data, edge, verify
from progression import by_product
from sympy import primerange

def hard(p,u):
    a,b,c,K,J=inverse_data(p,u)
    assert p%24==1 and u%8==6 and a%4==b%4==1 and c==2 and K%2==1
    assert K>=3 and J%2==1 and min(a,b)>=5
    assert (p+a)%4==(p*b+1)%4==2
    return a,b,K

def check(p,u,row,t):
    a,b,K=hard(p,u)
    q,A,B,C,D=row
    d=4*A*C*D-p
    assert A<=B and q*d==4*A*A*D+1 and 0<d<=p
    assert witness(p,A,C,d,2)[0]==(2,A,B,C,D,q)
    assert (u//2)%t==D%t==0
    g,L=u//(2*t),D//t
    H=K*g
    i,j=(d-a)//(2*t),(q-b)//(2*t)
    assert i%2==j%2==1 and (d,q)==(a+2*t*i,b+2*t*j)
    assert H+i==2*L*A*C and i<H
    k,h=(a*q-1)//(2*t),(b*d-1)//(2*t)
    assert k==2*g+j*a and h==2*g+i*b and min(h,k)>0
    assert 2*L*A*A==i*q+k==j*d+h
    if i>0:
        assert (H+1)**2>=2*L*(q+k)
    elif j>0:
        assert (H-1)**2>=2*L*(d+h)
    else:
        assert g>t
    left=(H+1)**2*(2*g-1)
    right=2*L*(2*g+2*t)
    assert left>=right
    if g==1:
        S=u+a+b+2
        assert (H+1)**2>=2*L*S
        if max(d,q)<4*D:
            assert L>=2 and (K+1)**2>=6*S
    direct=C==1 and ((i==1 and k==1) or (j==1 and h==1))
    if direct:
        assert (d+1)%A==0 and (p-1)%A==0 and d<p
        assert inverse_data(p,d)[:3]==(((d+1)//A,A,1) if A>1 else (1,1,0))
        verify(p,edge(p,d))
    if left==right:
        assert direct and i==1 and a==2*g-1 and j==-1
    if g>=3 and not direct:
        assert (H+3)**2*(2*g-1)>=2*L*((2*g-1)+3*(2*t+1))
    return (i>0,j>0),left==right,direct

def square(p,V):
    d,q,c,k,_=data(p,V)
    r=isqrt(c)
    if c!=r*r or k%r:return
    C=k//r
    assert d*q==1+V*r*r and min(d,q)>c and q*C>=2*r
    assert witness(p,r,C,d,2)[0]==(2,r,q*C-r,C,V//4,q)
    return q,r,q*C-r,C,V//4

def cases():
    for p,u,V in [(409,22,88),(2953,102,612),(7393,822,3836),
                  (2192257,313182,69596),(1201,94,68),(1201,22,308)]:
        cert(p)
        row=square(p,V)
        t=gcd(u//2,V//4)
        a,b,K=hard(p,u)
        _,eq,direct=check(p,u,row,t)
        assert eq==direct==(p in [7393,2192257])
        if p==2953:
            assert (K+1)**2==6*(u+a+b+2)
            assert (K+3)**2<6*(1+3*(2*t+1))
            verify(p,(1,422,8))
        print('p,U,t,row,equality',p,u,t,row,eq)
        if eq:
            d=V*row[1]*row[3]-p
            print('defect-one label',d,'triple',edge(p,d))
    p,u=1201,94
    cert(47)
    a,b,K=hard(p,u)
    assert (K+1)**2<2*(u+a+b+2)
    # Exhaust the whole length range independently of the retained-part bound.
    rows=by_product(p)
    assert all(D%47 for q,A,B,C,D in rows)
    print('p=1201 F2 rows, rows retaining 47',len(rows),0)
    assert square(1153,236) is None and data(1153,236)[2:4]==(4,5)
    print('root does not divide quotient',1153,236,data(1153,236))

def controls():
    counts=Counter()
    for p in primerange(73,850):
        if p%24!=1:continue
        cert(p)
        rows=by_product(p)
        labels=[u for u in range(6,p,8) if neg(p,u) and data(p,u)[2]==2 and data(p,u)[3]%2]
        actual={(V,r) for V in range(4,2*p,4) if (r:=square(p,V))}
        expected=set()
        for row in rows:
            q,A,B,C,D=row
            d=4*A*C*D-p
            if min(d,q)>A*A:
                expected.add((4*D,row))
            for u in labels:
                for t in divs(gcd(u//2,D)):
                    signs,eq,direct=check(p,u,row,t)
                    counts[signs]+=1
        assert expected==actual
    print('signed displacements (i>0,j>0), counts', sorted(counts.items()))
    assert len(counts)==4

if __name__=='__main__':
    cases()
    controls()
