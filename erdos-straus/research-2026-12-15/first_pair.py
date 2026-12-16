"""Exact symmetric and ordered minima, and a finite certificate of the defect barrier."""
from math import gcd,prod
from fractions import Fraction as F
from sys import argv
from subprocess import check_output
from sympy.ntheory.modular import crt
from shared13 import ff,cert,reach,base,L,pairs
from reuse143 import five
from d143 import ds
from dual import dual

P=76011513290161
R=5065434566641

def point(p,d,q):
    assert d%52==19 and q%52==11 and p%52==33
    u=(p+d)//52
    v=(p*q+1)//52
    h=(d*q-1)//52
    assert h==q*u-v and gcd(h,u*u)==gcd(h,v*v)
    return h//gcd(h,u*u)

def exact(p,d,q):
    assert point(p,d,q)==1
    u=(p+d)//52
    h=(d*q-1)//52
    g=gcd(u,h)
    a,c,D=h//g,u//g,13*g*g//h
    b=q*c-a
    assert D%13==0 and dual(p,a,b,c,D)[:2]==(q,d)
    print('exact d Q A B C D',d,q,a,b,c,D)

def square():
    starts=[int(crt([L,19,71],[b,t,52*y])[0]) for b in base for t in base[b] for y in (21,50)]
    if len(argv)>1:
        result=check_output([argv[1]],input=''.join(str(x)+'\n' for x in starts),text=True)
        assert tuple(map(int,result.split()))==(P,13030,1)
    assert P==starts[1]+19*71*L*13030
    five(P)
    u=(P+71)//52
    r=u//6
    cert(r)
    assert 6*r==u and r%71==32 and P%128==49
    assert not any(z%19==4 for z in ds(2*ff(u-1)))
    assert [z for z in ds(2*ff(u)) if z%71==15]==[u*u]
    q=(52*u*u+1)//71
    exact(P,71,q)
    assert 52*71*q==(P+71)**2+52
    exact(P,4127,167)
    assert [(d,q) for d in range(19,4128,52) for q in range(11,4128,52) if point(P,d,q)==1]==[(4127,167)]

def progression():
    p,M=6741727441,23334030720
    assert p%L==112561 and p%19==1 and p%128==81 and p%312==241
    assert M%(71*312)==0 and (p+71)//312%71==32
    H={3:(1,1),7:(2,2),11:(9,39),15:(8,16),19:(65,5)}
    forms=[(M,p),(M//312,(p+71)//312)]
    for q in H:
        for (a,b),h in zip([(1,q),(q,1)],H[q]):
            assert (a*p+b)%(4*h)==0 and a*M%(4*h*q)==0
            c=(a*p+b)//(4*h)
            forms.append((a*M//(4*h),c))
            assert not reach(q,ff(h)+[c]) & ({q-1} if a!=1 else {q-1,-p%q})
    assert len(forms)==12 and all(gcd(a,b)==1 for a,b in forms)
    assert all(a*y!=b*x for i,(a,b) in enumerate(forms) for x,y in forms[:i])
    counts=[sum(all((a*i+b)%r for a,b in forms) for i in range(r)) for r in sorted(set(ff(M)))]
    assert counts==[2,3,3,7,11,10,19,71]
    assert [(b,e) for b in ds([2,2,3,3]) for e in range(3) if (b*32**e)%71==15]==[(36,2)]
    assert all(b%19!=4 for b in (1,5,25))
    print('progression counts',counts)

def line(p,side,m,K):
    n=(p+m if side==0 else p*m+1)//52
    f=ff(n)
    for z in ds(f+f):
        k0=-pow(52*z,-1,m)%m
        for k in range(k0,K+1,m):
            if gcd(k,n*n//z)!=1:continue
            t=(52*k*z+1)//m
            d,q=(m,t) if side==0 else (t,m)
            assert point(p,d,q)==k
            yield d,q,k

def component(p,d,q,K):
    todo=[(0,d),(1,q)]
    seen=set();edges=set()
    while todo:
        i,m=todo.pop()
        if (i,m) in seen:continue
        seen.add((i,m))
        for a,b,k in line(p,i,m,K):
            todo.append((1-i,a if i else b))
            edges.add((a,b,k))
    return seen,edges

def barrier():
    five(R)
    for q in (435,115):
        for f in (1,2,6):assert next(pairs(R,q,f),None) is None
    cells=[(max(d,q),d,q,k) for d in range(19,2360,52) for q in range(11,2360,52)
           if (k:=point(R,d,q))<=3]
    assert sorted(cells)==[(435,435,115,2),(2359,2359,2039,1)]
    print('all defects through 3 in square',cells)
    exact(R,2359,2039)
    vertices,edges=component(R,435,115,41)
    print('component through 41',len(vertices),'vertices',len(edges),'edges')
    for edge in sorted(edges,key=lambda e:e[-1]):print(*edge)
    assert len(vertices)==9 and sorted(k for _,_,k in edges)==[2,6,9,14,22,23,31,38]
    path=[(435,115),(19,115),(19,11),(71,11),(71,42899942735110929167)]
    assert all((d==a)^(q==b) for (d,q),(a,b) in zip(path,path[1:]))
    assert [point(R,d,q) for d,q in path]==[2,42,4,5,1]
    exact(R,*path[-1])
    for p in (P,R):
        Y=(11*p+1)//52
        d=(156*Y*Y+1)//11
        assert point(p,d,11)==3

def margins():
    # Positive series log(x)=2 sum_{j>=0} t^(2j+1)/(2j+1), t=(x-1)/(x+1).
    def bounds(x):
        t=(x-1)/(x+1)
        assert 0<t<1
        lo=2*sum(t**(2*j+1)/(2*j+1) for j in range(24))
        return lo,lo+2*t**49/(49*(1-t*t))
    alpha,a,b,beta=map(F,('.634815','.365183','.577834','.000001'))
    assert a<1-alpha-beta and alpha<634816*beta and b*bounds(F(3))[0]>alpha
    lo,hi=bounds(b/a)
    assert b*hi-b+a<F('.052511') and alpha-F('.052511')>F('.5823')
    print('draft margins',float(b*bounds(F(3))[0]),float(alpha-(b*hi-b+a)))

if __name__=='__main__':
    square()
    progression()
    barrier()
    margins()
