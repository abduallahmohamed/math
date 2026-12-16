"""Exact replay of displaced factors, two parity shifts, and the K=3 rule."""
from math import gcd
from closure_check import cert, divs, ff, witness
from dual import pairs
from mutual_inverse import inverse_data, edge, lifted, neg, verify
from inverse_lifts import data
from retained_part import hard
from mutual_cube import bound

def displaced():
    for p,u,A,L in [(2953,102,5,3),(55057,342,3,27),(312673,2502,21,3),
                    (2767299889,189062,13,563)]:
        cert(p)
        a,b,K=hard(p,u)
        d,q=u+a,u+b
        m,n=a+2,b+2
        B=q-A
        W=m*n
        assert W==4*L*A*A+1 and K==2*L*A-1
        assert witness(p,A,1,d,2)[0]==(2,A,B,1,L*u//2,q)
        assert d*B==A*p+1 and d+ n==q+m==2*L*A*A
        s,v=m%A,n%A
        assert s*v%A==1 and neg(p,d)==neg(p,B)==(not neg(p,A))
        assert data(p,d)[:4]==((s*d+1)//A,A,s,(B+s)//A)
        assert data(p,B)[:4]==((v*B+1)//A,A,v,(d+v)//A)
        def test(P):
            S=[x for x in divs(P) if 1<x<p and neg(p,x)]
            E=[x for x in S if edge(p,x) or lifted(p,x)]
            return S,E
        S,E=test(W)
        print('displaced p,U,W prime factors,negative divisors,exits',p,u,ff(W),S,E)
        if p==2953:assert 7 in E
        if p==55057:assert not S and edge(p,d)
        if p==312673:assert S==[67,79] and not E
        if p==2767299889:
            P=A*(A*p+1)*W
            SD,ED=test(P)
            assert len(divs(P))==512 and len(SD)==144 and not ED
            assert P%17 and lifted(p,17)
            print('mixed factors, total,negative,exits, outside triple',ff(P),
                  len(divs(P)),len(SD),len(ED),lifted(p,17))
            for _,T in lifted(p,17):verify(p,T)

def labels(p):
    # At least one of a,b,K is <= floor(cuberoot(6p)).
    h=bound(6*p)
    candidates=set()
    for x in range(3,h+1,2):
        if x%4==1:
            candidates.update(divs(p+x))
            candidates.update(divs(p*x+1))
        for a in divs(2*p+x):
            J=(2*p+x)//a
            if (J+2)%x==0:
                candidates.add((a*((J+2)//x)-1)//2)
    return sorted(u for u in candidates if 1<u<p and u%8==6 and neg(p,u)
                  and data(p,u)[2]==2 and data(p,u)[3]%2)

def shifts(p,U,r=1):
    a,b,K=hard(p,U)
    J=K*b-2
    return sorted({v+2*r*s*t for v,X in [(a,K),(b,J)]
                   for t in divs(X*U//2) for s in [-1,1] if v+2*r*s*t>0})

def families(p,q):
    # Compare signed divisor search with direct pair enumeration, including
    # q greater than p. Factor first and generate the square's divisors.
    assert q%4==3 and gcd(p,q)==1
    N,M=(p+q)//4,(p*q+1)//4
    S={x%q for x in divs(N*N)}
    T={x%q for x in divs(M*M)}
    w=-pow(4,-1,q)%q
    hits={f for f,y in [(1,(-N)%q in S),(2,w in T),(6,w in S)] if y}
    assert hits=={f for f in [1,2,6] if next(pairs(p,q,f),None)}
    return hits

def counter():
    p=417169
    cert(p)
    us=labels(p)
    assert us==[32126]
    assert us==[u for u in range(6,p,8) if data(p,u)[2]==2 and
                data(p,u)[3]%2 and neg(p,u)]
    u=us[0]
    Z=shifts(p,u)
    assert len(Z)==16 and all(not families(p,q) for q in Z)
    print('all hard labels, inverse data, failed shifts',us,inverse_data(p,u),Z)
    assert 391 in shifts(p,u,3) and 391==469-2*3*13
    assert families(p,391)=={1}
    assert witness(p,26,1,1143,1)[0]==(1,26,365,1,11,391)
    assert families(p,3)=={1,2,6}
    print('escape with multiplier 3',witness(p,26,1,1143,1))
    print('separate shift 3',witness(p,1,16,4*16*2219-1,1))
    p=50929
    cert(p)
    u,=labels(p)
    assert u==17894 and [(q,families(p,q)) for q in shifts(p,u)
                         if families(p,q)]==[(11,{1,6})]
    print('why both orientations matter',p,u,11,sorted(families(p,11)))

def ratio(p,u):
    a,b,K=hard(p,u)
    J=K*b-2
    assert a*J==2*p+K and gcd(a,8*K)==1
    R={a//x*y for x in divs(a) for y in divs(J) if (y-(1+2*K)*x)%(8*K)==0}
    assert R=={d for d in divs(2*p+K) if (p+d)%(8*K)==0}
    for d in R:witness(p,2,K,d,2)
    assert sorted((2*p+K)//d for d in R)==[x for x in divs(2*p+K)
                                         if (x+K+2)%(8*K)==0]
    for d in divs(2*p+K):
        if (d+1)%(8*K)==0:witness(p,K,2,d,1)
    return sorted(R)

def three():
    for p in [313,1129,1201,50929,417169,380377]:
        cert(p)
        H=labels(p)
        for u in H:ratio(p,u)
        for k in sorted(set(range(3,32,2))|{data(p,u)[3] for u in H}):
            T=2*p+k
            r=1 if k%4==1 else 5
            found=[]
            for j in divs(T):
                if (j+2-r*k)%(8*k):continue
                a,b=T//j,(j+2)//k
                assert (a+p-6*k)%(8*k)==0
                if min(a,b)>1:found.append((p+a)//k)
            assert sorted(found)==[u for u in H if data(p,u)[3]==k]
            left={T//d for d in divs(T) if (p+d)%(8*k)==0}
            assert left=={x for x in divs(T) if (x+k+2)%(8*k)==0}
            for d in divs(T):
                if (d+1)%(8*k)==0:witness(p,k,2,d,1)
                if (d+p)%(8*k)==0:witness(p,2,k,d,2)
        T=2*p+3
        E=[d for d in divs(T) if d%24==17]
        assert [(p+a)//3 for a in E]==[u for u in H if data(p,u)[3]==3]
        if E:
            D=[d for d in divs(T) if d%24==23]
            assert bool(D)==any(x%4==3 for x in ff(T))
            for a in E:assert ratio(p,(p+a)//3)==D
            for d in D:witness(p,3,2,d,1)
            print('K=3 p, factors, starts, common divisors',p,ff(T),E,D)
    assert not ratio(313,110)
    assert 3007 in ratio(380377,22390)
    print('ratio escape',witness(380377,2,17,3007,2))
    print('same divisor in both families',witness(1129,2,3,119,2),
          witness(1129,3,2,119,1))

if __name__=='__main__':
    displaced()
    counter()
    three()
