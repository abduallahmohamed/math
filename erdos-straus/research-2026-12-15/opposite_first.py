"""Least Q, omitted factors and switch certificates. Local exact replay."""
from math import gcd
from functools import lru_cache
from retained_prime import cert,divs,check
from shared13 import ff

def project(x,q):
    return min(x%q,(-x)%q)

@lru_cache(None)
def residues(n,q):
    return frozenset(d%q for d in divs(n))

def hit(n,q):
    D=residues(n,q)
    found=any((-x)%q in D for x in D)
    if 4*n%q==1:assert found==any((4*h+1)%q==0 for h in divs(n*n))
    return found

def replay(p,q,expect,strict=False):
    cert(p)
    assert p%24==1
    for t in range(3,q,4):
        assert not hit((p*t+1)//4,t)
    if strict:
        for t in range(3,q+1,4):
            assert all((4*h+1)%t for h in divs(((p+t)//4)**2))
    m=(p*q+1)//4
    assert hit(m,q)
    small={a for a in divs(m) if a<q}
    D=residues(m,q)
    assert all((-x)%q not in D for x in small)
    pairs=[(x,y,m//(x*y)) for x in divs(m) for y in divs(m)
           if x<y and gcd(x,y)==1 and (x+y)%q==0]
    assert pairs==expect
    print('p,Q,prime factors,small,reduced pairs',p,q,ff(m),sorted(small),pairs)
    for b,B,s in pairs:
        f=(4*s*b*b+1)//q
        assert f*q==4*s*b*b+1
        check(p,f,q)

def equal(w,q):
    return min((w//(b*B),b,B) for b in divs(w) for B in divs(w//b)
               if b<=B and (b-B)%q==0)

def packing(w,q):
    s,b,B=equal(w,q)
    assert len(set(ff(s)))==len(ff(s))
    g=sum(gcd(i,q)==1 for i in range(q))//2
    A={project(x,q) for x in divs(s)}
    R={project(x*pow(y,-1,q),q) for x in A for y in A}
    T={project(x*x*pow(b*B,-1,q),q) for x in divs(b*B)}
    forced=len(A)<len(divs(s)) or len(R&T)>1
    chain=[1]
    for v in ff(b)+[pow(x,-1,q) for x in ff(B)]:
        chain.append(chain[-1]*v*v%q)
    Z={project(x,q) for x in chain}
    if not forced:
        assert len(A)*len(Z)<=g and len(R)+len(T)<=g+1
    if forced:assert hit(w,q)
    return (s,b,B), sorted(A),sorted(R),sorted(T),sorted(Z),forced

def structure11():
    from collections import deque
    todo=deque([(frozenset({1}),1,False)])
    seen=set()
    signatures=set()
    while todo:
        E,t,n=todo.popleft()
        if (E,t,n) in seen:continue
        seen.add((E,t,n))
        D=E|{3*x%11 for x in E}
        if D&{8,10}:continue
        if t==1 and n:signatures.add(tuple(sorted(D)))
        for v in range(2,11):
            todo.append((E|{v*x%11 for x in E},t*v%11,n or pow(v,5,11)==10))
    assert signatures=={(1,2,3,6,7),(1,2,3,4,6,7,9)}
    print('Q=11 surviving sets with nonsquare',sorted(signatures))

if __name__=='__main__':
    structure11()
    replay(157321,11,[(51,499,17)])
    replay(54365809,43,[(3769,5347,29)])
    assert 3769**2*43>584432447
    replay(2415658249,35,[(113,114827,1629)],True)
    replay(67424628049,35,[(101,109,53589381)])
    assert not hit((157321*7+1)//4,7)
    assert hit((157321*15+1)//4,15)
    for q,w in [(11,51*499),(43,3769*5347),(35,101*109),(35,113*114827),(15,8)]:
        print('q,W,split,A,R,T,Z,forced',q,w,packing(w,q))
    assert not hit((241*15+1)//4,15)
    assert packing(8,15)==((2,2,2),[1,2],[1,2,7],[1,4],[1,4],False)

def square_test(p,q):
    cert(p)
    assert all(not hit((p*i+1)//4,i) for i in range(3,q,4))
    m=(p*q+1)//4
    K={x*x%q for x in range(q) if gcd(x,q)==1}
    allowed=[u for u in divs(m) if -u%q in K]
    primitive=[u for u in allowed if all(u%v for v in allowed if v<u)]
    winners={u for u in allowed if any((4*u*t*t+1)%q==0 for t in divs(m//u))}
    assert winners and not (winners&set(primitive))
    print('p,Q,minimal square classes,winning omissions',p,q,primitive,sorted(winners))

if __name__=='__main__':
    square_test(2689,7)
    square_test(169807029841,23)
