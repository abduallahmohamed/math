"""Reproduce finite obstructions to complementary-factor descent. Run with assertions."""
from math import gcd
from fractions import Fraction
from functools import cache
from closure_check import cert, divs, ff
from dual import pairs, triple

def neg(p,x):
    return pow(x,p//2,p)==p-1

def seed(p,r):
    cert(p)
    assert p%24==1 and neg(p,r) and all(not neg(p,x) for x in range(1,r))
    cert(r)

def row(p,x):
    assert 0<x<p and neg(p,x)
    a=-p%(4*x)
    b=pow(a,-1,4*x)
    U,V=(p+a)//(4*x),(p*b+1)//(4*x)
    assert 4*x*U==p+a and 4*x*V==p*b+1 and a%4==b%4==3
    assert V==pow(4*x,-1,p) and pow(4*V,-1,p)==x
    assert pow(-p,-1,4*V)==b and (p+4*V-1)//(4*V)==(x+b-1)//b
    assert -p%(8*x)==a+4*x*(U%2) and pow(-p,-1,8*x)==b+4*x*(V%2)
    return a,b,U,V

@cache
def test(p,q):
    assert q%4==3 and gcd(p,q)==1
    hits=[]
    for W,targets in [((p+q)//4,[(1,-1),(6,-p)]),((p*q+1)//4,[(2,-1)])]:
        F=ff(W)
        S={1}
        for r in F:
            S={i*pow(r,j,q)%q for i in S for j in [0,1,2]}
        print(' q',q,'W',W,'signed primes',[(-r if neg(p,r) else r) for r in F],'support',len(S))
        for f,t in targets:
            hit=next(pairs(p,q,f),None)
            assert ((t*W)%q in S)==bool(hit)
            if hit:
                A,B,C,D=hit
                den=triple(p,f,(A,D if f==6 else B,q))
                assert min(den)>0 and sum(Fraction(1,d) for d in den)==Fraction(4,p)
                hits.append((f,hit,den))
    print(' hits',hits)
    return hits

def closed(p,r,mode,expected):
    seed(p,r)
    todo={r}
    seen=set()
    labels=set()
    while todo:
        x=min(todo)
        todo.remove(x)
        seen.add(x)
        a,b,U,V=row(p,x)
        labels.update([a,b])
        W=[U,V] if mode in ('prime','cofactor') else [x*U,x*V]
        if mode=='both':
            W.extend([(p*a+1)//4,(p+b)//4])
        factors=ff if mode=='prime' else divs
        nxt={s for w in W for s in factors(w) if neg(p,s)}
        assert all(0<s<p for s in nxt)
        print(p,mode,x,a,b,U,V,'to',sorted(nxt))
        todo.update(nxt-seen)
    assert seen==expected
    for q in sorted(labels):
        assert not test(p,q)
    print('closed',len(seen),'states',len(labels),'labels')
    return labels

def lift(p,r,q,f):
    assert q in row(p,r)[:2]
    assert any(h[0]==f for h in test(p,q))

def constructed(p,mode):
    L=(p-1)//24
    u=(p+27)//116
    v=43*u-10
    z=(22*p+29)//27
    h=(88*u+1)//27
    assert p==116*u-27 and u%27==23 and 4*u*z==p*h+1
    for n in [L,u,v,z]:
        cert(n)
    print('prime pair',p,L,'L mod 210',L%210)
    assert closed(p,29,mode,{29,u,v,z})=={27,43,h,4*v-p,4*z-p}
    assert row(p,58)[:2]==(143,159)
    g=1
    for j in range(2,29):
        o=12*L
        for l in (2,2,3,L):
            if o%l==0 and pow(j,o//l,p)==1:
                o//=l
        assert pow(j,o,p)==1
        if j==2:
            print('order 2',o)
        g=g*o//gcd(g,o)
    print('index in squares of subgroup generated below 29',12*L//g)
    return u,v,z,h

if __name__=='__main__':
    p=600889
    cert(25037)
    assert p==24*25037+1
    closed(p,17,'prime',{17,8837,278353,43,157})
    assert 301 in divs(row(p,8837)[3])
    lift(p,301,479,2)
    p=522601
    closed(p,11,'cofactor',{11,320687})
    assert 22 in divs(11*row(p,11)[2])
    lift(p,22,71,2)
    p=5906926364089
    constructed(p,'matched')
    lift(p,58,143,1)
    p=11003449999369
    constructed(p,'both')
    lift(p,58,143,1)
    assert (p+143)%(4*2001)==0 and (1+2001)==14*143
    print('exact exit',triple(p,1,(1,2001,143)))
    p=77267520148009
    u,v,z,h=constructed(p,'matched')
    core={29,u,v,z}
    labels={q for x in core for q in row(p,x)[:2]}
    extra={s for q in labels for w in [(p+q)//4,(p*q+1)//4]
           for s in divs(w) if s<p and neg(p,s)}-core
    doubles={2*x%p for x in core}
    assert len(extra)==13 and len(doubles)==4 and not extra & doubles
    print('additional negative divisors below p', sorted(extra))
    print('doubled states',sorted(doubles))
    extended={q for x in extra|doubles for q in row(p,x)[:2]}
    print('distinct labels in one extra move including originals',len(extended|labels))
    for q in sorted(extended):
        assert not test(p,q)
    assert row(p,116)[:2]==(375,391)
    lift(p,116,375,1)
    lift(p,116,375,6)
    lift(p,116,391,2)
    # An unfactored cofactor is allowed as one indivisible block.
    from shared13 import reach
    p=5906926364089
    k=0
    while (x:=29<<k)<p:
        a,b,U,V=row(p,x)
        A=reach(a,[2]*k+[29,U])
        B=reach(b,[2]*k+[29,V])
        assert not ({-1%a,-p%a}&A) and -1%b not in B
        k+=1
    assert k==38
    print('no matched hit with intact cofactors over',k,'ordinary powers at',p)
    p=3361
    seed(p,11)
    x=11
    initial=set()
    for k in range(98):
        a,b,U,V=row(p,x)
        if (11<<k)<p:
            initial.update([a,b])
        hits=[(q,f) for q in (a,b) for f in (1,2,6) if next(pairs(p,q,f),None)]
        if k<97:
            assert not hits and not test(p,a) and not test(p,b)
        else:
            assert x==635 and hits==[(99,6)] and len(initial)==9
            assert not test(p,a)
            lift(p,x,99,6)
            print('ordinary labels',sorted(initial),'first modular hit',k,x,hits)
        x=2*x%p
    for p,expected in [(1129,[11,26]),(3049,[])]:
        cert((p-1)//24)
        seed(p,11)
        direct=[]
        rows=[]
        for x in range(1,p):
            if not neg(p,x):
                continue
            a,b,U,V=row(p,x)
            assert ((p+x)%a==0)==((4*U+1)%a==0)
            if (p+x)%a==0:
                direct.append(x)
            if (x+1)%b==0:
                C=(x+1)//b
                d=4*C*V-p
                assert x*d==p+C and 8*x<=3*p+1 and d%4==3
                rows.append((x,b,C,d,neg(p,C)))
        assert direct==expected==sorted(C for B,Q,C,d,sign in rows if sign and d<4*C)
        independent=sorted((B,Q,C,d,neg(p,C)) for C in range(1,(p+3)//8+1)
                           for d in divs(p+C) if (p+d)%(4*C)==0
                           for B in [(p+C)//d] for Q in [(B+1)//C])
        assert rows==independent
        print('direct',p,direct,'A=1 rows (B,Q,C,d,C negative)',rows)
        if p==3049:
            assert len(rows)==3 and all(not r[-1] for r in rows)
            print('exit via B',triple(p,2,(1,43,11)))
    p=23209
    seed(p,11)
    cert(967)
    assert p==24*967+1 and 967%35==22
    for r,limit in [(57,None),(19,73),(11,1)]:
        x=r
        for k in range(967):
            a,b,U,V=row(p,x)
            if (x+1)%a==0 or (x+1)%b==0:
                assert k==limit
                print('unit ratio hit',r,k,x,a,b)
                break
            x=2*x%p
        else:
            assert x==r and limit is None and pow(2,967,p)==1
            print('unit ratio orbit miss',r,967)
    assert 57%19==0
    lift(p,57,47,2)
