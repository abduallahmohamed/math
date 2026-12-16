"""Auxiliary graph only. Test separately the original legal route and exact exits."""
from math import gcd,isqrt
from functools import lru_cache
from two19_check import neg,cert,check,divs,nu
from monotone_seed import targets,route,info

def approx(p,t):
    k=isqrt(p)
    pts=sorted((i*t%p,i) for i in range(k+1))
    pts.append((p,0))
    a,b=min((v-u,j-i) for (u,i),(v,j) in zip(pts,pts[1:]))
    assert 1<=a<=k and 1<=abs(b)<=k and (t*b-a)%p==0
    return a,b

@lru_cache(None)
def squares(p):
    t=next(t for t in range(2,p) if neg(p,t))
    a,b=approx(p,pow(t,(p-1)//4,p))
    a,b=a,abs(b)
    if b%2:a,b=b,a
    assert a*a+b*b==p and not b%2 and not neg(p,a) and not neg(p,b//2)
    return a,b

def plan(p,start,goal):
    cert(p)
    assert p%24==1 and 0<start<p and 0<goal<p and neg(p,start) and neg(p,goal)
    k=isqrt(p)
    edges=[]
    x=start
    def arc(h,extract=False):
        nonlocal x
        assert 1<=h<=k and neg(p,h)==extract
        m=pow(4*x,-1,p)
        j=-m*pow(p,-1,h)%h if h>1 else 0
        y=h if extract else (m+j*p)//h
        q=pow(-p,-1,4*x)+4*x*j
        assert 0<=j<h and q%4==3 and p*q+1==4*x*(m+j*p)
        assert 0<y<p and (m+j*p)%y==0 and neg(p,y)
        edges.append((x,j,y))
        x=y
    a,b=approx(p,goal)
    A,B=squares(p)
    if neg(p,a):
        arc(a,True)
        arc(1);arc(abs(b))
        if b<0:
            for _ in range(2):arc(A);arc(B)
    else:
        arc(abs(b),True)
        arc(1)
        arc(a);arc(1)
        if b<0:
            for _ in range(2):arc(A);arc(B//2)
        else:arc(4);arc(1)
    assert x==goal and len(edges)<=8
    return edges

def bridge(p,f,q):
    n,m,h,e,g=info(p,f,q)
    assert f<p and e==0
    b=h//g
    s=g//b
    k=n//g
    assert h==s*b*b and n==s*b*k and m==s*b*(k*q-b) and neg(p,s)
    if neg(p,n):
        opts=[('N',f,n)]
    elif neg(p,k):
        opts=[('N',f,s*b),('M',q,s*b)]
    else:
        opts=[('N',f,max(b,s*k)),('M',q,b)]
    j,side,label,x=min((t//(4*x),side,t,x) for side,t,x in opts)
    assert 0<x<p and neg(p,x) and 32*j**4<p
    base=(-p)%(4*x) if side=='N' else pow(-p,-1,4*x)
    w=n if side=='N' else m
    assert label==base+4*x*j and w%x==0 and w*w%h==0 and (4*h+1)%label==0
    check(p,f,q)
    return j,side,label,x

def first(p):
    for f in range(3,p,4):
        for h in divs(((p+f)//4)**2):
            if (4*h+1)%f==0:return f,(4*h+1)//f
    raise ValueError('no exit')

if __name__=='__main__':
    for p in (73,97,241,1033,1201,2521,3049):
        start=nu(p)
        lengths={len(plan(p,start,t)) for t in range(1,p) if neg(p,t)}
        rows=[bridge(p,f,q) for f,q in targets(p) if f<p]
        print('p, arc lengths, smaller exits, largest chosen j',p,sorted(lengths),len(rows),max(row[0] for row in rows))
        route(p,*first(p))
    p=1033
    n,m,h,e,g=info(p,111,67)
    assert max(d for d in divs(n) if d<p and neg(p,d))==26
    assert max(d for d in divs(m) if d<p and neg(p,d))==13
    assert 4*n*m//h-p>4*p
    assert bridge(p,111,67)[0]==1
    for p in (5929517521,3661462081,67424628049):
        cert(p)
        f,q=first(p)
        w=bridge(p,f,q)
        print('p, exit, lift, auxiliary path',p,(f,q),w,plan(p,nu(p),w[-1]))
