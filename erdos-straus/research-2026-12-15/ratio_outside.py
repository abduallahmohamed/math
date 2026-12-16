"""Minimum number of residual occurrences for a fixed hit, direct and reduced."""
from math import gcd
from sympy import divisors,factorint
from monotone_seed import cert,check,info,targets
def omega(x):return sum(factorint(x).values())
def cost(p,f,Q):
    check(p,f,Q)
    N,_,H,e,g=info(p,f,Q)
    C=gcd(N,p-1)
    B=N//C
    A=N*H//(g*g)
    assert N%A==0
    k=omega(A//gcd(A,C))
    direct=[]
    for j in divisors(C*C):
        if H%j:continue
        w=H//j
        if B*B%w:continue
        assert pow(w,p//2,p)==p-1
        direct.append(omega(w*B//gcd(w,B)**2))
        if direct[-1]==1:
            assert (w%B==0 or B%w==0)
            r=max(w,B)//min(w,B)
            assert pow(r,p//2,p)+pow(B,p//2,p)==p
            assert ((C*r+p*j) if w<B else (p*j*r+C))%f==0
    assert min(direct)==k
    return k
for p in (73,97,193,241,1201,3049,20521,2521):
    cert(p)
    rows=[(cost(p,f,Q),f,Q) for f,Q in targets(p)]
    print('p, orientations, min (cost,f,Q), max cost',p,len(rows),min(rows),max(rows)[0])
    if min(rows)[0]>1:break
