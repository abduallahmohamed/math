"""Faithful rotation test and independent exponent choices across shifts."""
from fractions import Fraction
from itertools import product
from math import prod
from dual import pairs,triple,factorint
def mul(A,B):
    return [[sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
R=[[Fraction(x,3) for x in row] for row in [[2,-1,2],[2,2,-1],[-1,2,2]]]
T={1:[[int(i==j) for i in range(3)] for j in range(3)]}
for k in range(1,6):T[3**k%7]=mul(T[3**(k-1)%7],R)
assert len(set(str(T[x]) for x in T))==6
assert all(mul(T[x],T[y])==T[x*y%7] for x in T for y in T)
assert sum(T[6][i][i] for i in range(3))==-1
print('distinct matrices',len(T),'products',len(T)**2,'half turn trace -1')
for p,q,f,r in [(1321,7,1,83),(241,7,1,31),(241,71,2,31)]:
    W=(p+q)//4 if f==1 else (p*q+1)//4
    S=set()
    P=list(pairs(p,q,f))
    for a,b,c,d in P:
        triple(p,f,(a,b,q))
        S.add(factorint(a).get(r,0)-factorint(b).get(r,0))
        if q==7:assert mul(T[a%7],T[pow(b,-1,7)])==T[6]
    print('p q W shared factor exponent, ratios',p,q,W,r,sorted(S),[(a,b) for a,b,c,d in P])
    if p==241:assert S==({-1,1} if q==7 else {0})
for q in [31,47]:
    p=73
    assert not any(next(pairs(p,q,f),None) for f in (1,2,6))
    n=(p+q)//4
    assert n%2==0
    order=next(i for i in range(1,q) if pow(2,i,q)==1)
    print('p=73 q, N, order of 2',q,n,order)
    assert order==(5 if q==31 else 23)
