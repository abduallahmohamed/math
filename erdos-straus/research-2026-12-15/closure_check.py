"""Exact arithmetic certificates for the two divisor searches and the direct graph."""
from fractions import Fraction
from math import gcd,prod
from subprocess import check_output
from sys import argv
from functools import lru_cache
from d143 import ds
from shared13 import cert,ff
from reuse143 import five
from closure_filter import extra

X=8022375438
P=480*X+1
@lru_cache(None)
def divs(n):
    return tuple(sorted(ds(ff(n))))

def urows(p,c):
    return [d for d in divs(p+c) if (d+p)%(4*c)==0]

def witness(p,A,C,d,f):
    y=1 if f==1 else p
    S=A+p*C if f==1 else A*p+C
    assert S%d==0 and (d+y)%(4*A*C)==0
    B=S//d;D=(d+y)//(4*A*C)
    Q,r=divmod(A+B,C)
    assert not r and 4*A*B*D==(p+Q if f==1 else p*Q+1)
    Z=A*B*D;U=A*C*D;V=B*C*D
    den=(Z,p*U,p*V) if f==1 else (p*Z,U,V)
    assert sum(Fraction(1,x) for x in den)==Fraction(4,p)
    return (f,A,B,C,D,Q),den

def misses4(p):
    assert p%24==1
    a=[r%8 for r in ff(p+2)]
    b=set(r%12 for r in ff((p+3)//4))
    T=(p+4)%16
    J,K={5:(7,13),13:(15,5)}[T]
    s=[r%16 for r in ff(p+4) if r%16!=1]
    cases=[set(s)<={5,9,13},set(s)<={3,J} and s.count(3)==1 and s.count(J)%2==1,
           sorted(s)==sorted([3,3,K]),set(s)<={J,T} and s.count(T)==1 and s.count(J)>0 and s.count(J)%2==0]
    flags=[set(a)<={1,3},b<={1,5} or b<={1,7},any(cases)]
    assert flags==[not urows(p,c) for c in [2,3,4]]
    return flags

def profiles():
    # Independently check the c=4 hit/miss description on a finite automaton.
    for T,J,K in [(5,7,13),(13,15,5)]:
        # Keep reachable products and enough multiplicities to classify both ways.
        start=(1,frozenset([1]),0,0,0,0,False)
        seen=set();todo=[start];profiles=set()
        while todo:
            node=todo.pop()
            if node in seen:continue
            seen.add(node)
            t,S,i,j,k,a,other=node
            if t==T:
                # Saturate 3 at 3, J at positive parity 1/2, K and T at two.
                kinds=[all(x%4==1 for x in S), (i,j,k,a)==(1,1,0,0),
                       (i,j,k,a)==(2,0,1,0),(i,j,k,a)==(0,2,0,1)]
                miss=11 not in S and (4-T)%16 not in S
                assert miss==(kinds[0] or (not other and any(kinds[1:])))
                if miss:profiles.add(kinds.index(True))
            for r in range(3,16,2):
                todo.append((t*r%16,S|frozenset(x*r%16 for x in S),
                    min(3,i+(r==3)),(1 if j!=1 else 2) if r==J else j,
                    min(2,k+(r==K)),min(2,a+(r==T)),other or r not in [3,J,K,T]))
        assert profiles=={0,1,2,3}
        print('c=4 total, automaton states, miss patterns',T,len(seen),len(profiles))

def simple():
    p=2549575941361
    five(p)
    assert all(misses4(p))
    tested=[1<<j for j in range(p.bit_length()) if 8*(1<<j)<=p+3]
    assert not any(urows(p,c) for c in tested+list(range(1,14)))
    assert 111 in urows(p,14)
    print('power-of-two misses',p,len(tested),tested[-1],'first hit',witness(p,1,14,111,2)[0])
    p=4798081;cert(p)
    assert all(misses4(p))
    seen=set();todo=[1,2,3,4]
    while todo:
        c=todo.pop()
        if c in seen:continue
        seen.add(c)
        for A in (1,2):
            for d in divs(A*p+c):
                if (p+d)%(4*A):continue
                n=(p+d)//(4*A)
                assert n%c
                todo.extend(divs(n))
    assert seen=={1,2,3,4,1199521,2399041}
    print('restricted closure',p,sorted(seen),'escape',witness(p,1,5,64839,2)[0])

def search():
    # Optional replay of the targeted candidate finder. No search needed to verify P.
    assert [x for x in range(77) if all(gcd(77,1+a*x)==1 for a in
            (480,160,320,120,240,360)) and all(gcd(77,t)==1 for t in extra(x))]==[0,63]
    if len(argv)>1:
        candidates=check_output([argv[1],'3000000001',str(X+1)],text=True).split()
        assert str(X) in candidates
        assert all(all(q%4==1 for q in ff(n)) for n in extra(X))

def closed():
    p=P;cert(p)
    assert all(misses4(p))
    a,b,c=(p+3)//4,(p+1)//2,(3*p+1)//4
    for r in (a,b,c,(p+2)//3,(2*p+1)//3):cert(r)
    print('prime and normalized factors',p,a,b,c,(p+2)//3,(2*p+1)//3)
    for val in extra(X):
        fs=ff(val)
        assert all(r%4==1 for r in fs)
        print(val,'=',*fs)
    seeds={(x,y) for x in range(1,5) for y in range(1,5) if x*y<=4}
    seen=set();todo=list(seeds);live=set()
    while todo:
        A,C=todo.pop()
        if (A,C) in seen:continue
        seen.add((A,C))
        for w in {A*p+C,A+C*p}:
            for d in divs(w):
                if d%4!=3:continue
                live.add((A,C,d))
                for t in (1,p):
                    n=(t+d)//4
                    assert n%(A*C) and n in {1,a,b,c}
                    todo.extend((x,y) for x in divs(n) for y in divs(n//x))
    assert seen==seeds|{(1,v) for v in [a,b,c]}|{(v,1) for v in [a,b,c]}
    assert live=={(x,y,d) for x,y in [(1,2),(2,1)] for d in [3,p+2,2*p+1]}
    print('closed states, triples with allowed d',len(seen),sorted(live))
    assert (p-1)%20==0 and (p+4)%5==0
    for A,C,f in [(1,5,2),(5,1,1)]:
        print('outside (f,A,B,C,D,Q), denominators',*witness(p,A,C,193679,f))
    assert 5 not in [x*y for x,y in seen]

def direct_path(p,A,C):
    m=A*C
    assert 1<=m<p
    path=[(A,C)]
    while m!=1:
        k=-p%m
        assert 0<k<m
        path.append((1,k));m=k
    path.reverse()
    assert all((p*x+y)%(a*b)==0 for (x,y),(a,b) in zip(path,path[1:]))
    return path
if __name__=='__main__':
    profiles()
    simple()
    search()
    closed()
    print('direct path',direct_path(P,1,5))
