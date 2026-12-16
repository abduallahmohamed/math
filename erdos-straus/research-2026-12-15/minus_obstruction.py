"""Test specific proposed descents for negative continued fractions."""
from mutual_inverse import minus_cf, neg
from omission import enumerate_hit
from sympy import isprime

def cont(ds):
    x,y=0,1
    for d in ds:x,y=y,d*y-x
    return y

def parts(p,u,intermediate=False):
    ds=minus_cf(p,u)
    assert cont(ds)==p and cont(ds[1:])==u
    s={1}
    for w in (ds,ds[::-1]):
        for i in range(len(ds)):
            for j in range(i,len(ds)):
                for t in range(1 if intermediate else w[j],w[j]+1):
                    v=cont(w[i:j]+[t])
                    if 0<v<p:s.add(v)
    return s

def short(p):
    return {u for u in range(2,p) if neg(p,u)
            and (-p%u)*(-pow(p,-1,u)%u)<=u+1}

def inv(p,S):
    return S|{pow(x,-1,p) for x in S}

def signed(p,S):
    return S|{p-x for x in S}

if __name__=='__main__':
    p,u=2521,159
    C=parts(p,u,True);T=short(p)
    assert isprime(p) and neg(p,u) and len(minus_cf(p,u))==4
    assert not T & signed(p,inv(p,C))
    print(p,u,minus_cf(p,u),'intermediate count',len(C),'missed',sorted(T))
    p,u=196561,22
    C=parts(p,u);T=short(p)
    assert isprime(p) and neg(p,u) and len(minus_cf(p,u))==4
    assert all(len(minus_cf(p,v))>4 for v in range(2,u) if neg(p,v))
    print(p,u,minus_cf(p,u),'continuants',sorted(C),'short targets',len(T))
    S={1};H=inv(p,C)
    for k in range(1,10):
        S={x*y%p for x in S for y in H}
        hits=T & signed(p,S)
        assert bool(hits)==(k==9)
        print(k,len(signed(p,S)),sorted(hits))
    for p,u in [(2222089,37),(121081,17),(5113,2708),(4129,2860)]:
        assert isprime(p) and neg(p,u)
        least=all(not neg(p,v) for v in range(2,u))
        Q=sorted(q for q in parts(p,u) if q%4==3)
        assert Q and all(not enumerate_hit(p,q,f) for q in Q for f in (2,6))
        print(p,u,minus_cf(p,u),'least',least,'misses',Q)
