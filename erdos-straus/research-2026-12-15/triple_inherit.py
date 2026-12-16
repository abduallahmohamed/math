"""All triples from a missed prefix, including repeated factors and either orientation."""
from math import gcd,lcm
from itertools import combinations_with_replacement
from inherited_pair import divs,nu,cert,check,M,miss
from functools import lru_cache
from sympy import factorint

@lru_cache(None)
def cover(n):
    a=1
    for r,e in factorint(n).items():a*=r**((e+1)//2)
    return a

def labels(p,x,y,z):
    H=x*y*z
    A=lcm(x,y,z)
    D=A*cover(H//gcd(H,A*A))
    assert H%(D)==0 and (D*D)%H==0
    m=4*D;f=-p%m;Q=pow(f,-1,m)
    T=4*H+1
    for t in sorted({f,Q}):
        if t*t>T or T%t:continue
        a,b=(t,T//t) if t==f else (T//t,t)
        assert (p+a)%m==0 and (p*b+1)%m==0
        check(p,a,b)
        yield a,b
    if f==Q and f*f<T and T%f==0:
        check(p,T//f,f)
        yield T//f,f

def test(p,K):
    cert(p)
    S={}
    for q in range(3,K+1,4):
        for name,w in (('N',(p+q)//4),('M',M(p,q))):
            assert all((4*h+1)%q for h in divs(w*w))
            for x in divs(w):S.setdefault(x,(name,q))
    # Drop the individual requirement x,y|N: only xy|N² is needed here.
    for x,y in combinations_with_replacement(sorted(S),2):
        a,b=cover(x),cover(y)
        D=a*b//gcd(a*a//x,b*b//y)
        H=x*y
        assert D*D%H==0 and H%D==0
        T=4*H+1
        f=-p%(4*D)
        Q=pow(f,-1,4*D)
        if any(t*t<=T and T%t==0 for t in (f,Q)):
            print('raw pair',p,x,y,f,Q,S[x],S[y])
            assert p==6541736041 and (x,y)==(37,160)
            assert check(p,119,199)
            break
    else:
        print('no raw pair',p)
        assert p!=6541736041
    count=0
    for x,y,z in combinations_with_replacement(sorted(S),3):
        count+=1
        for f,Q in labels(p,x,y,z):
            assert min(f,Q)>K
            print(p,K,len(S),'hit',x,y,z,f,Q,S[x],S[y],S[z],flush=True)
            return x,y,z,f,Q
    print(p,K,len(S),'no hit',count,flush=True)

if __name__=='__main__':
    for p,k in [(6541736041,51),(27420121,35),(169807029841,19),(555361,11)]:
        row=test(p,k)
        assert bool(row)==(p==6541736041)
    p=27420121
    print("unrestricted primes",p,check(p,1559,95))
    assert 4*(2*3**2*11**2*17)+1==1559*95
    W=[w for q in range(3,36,4) for w in (M(p,q),(p+q)//4)]
    assert all(any(w%r==0 for w in W) for r in [2,3,11,17])
    p=555361
    neg=set()
    for q in (3,7,11):
        for W in (M(p,q),(p+q)//4):
            neg.update(r for r in factorint(W) if pow(r,p//2,p)==p-1)
    assert neg=={541,941}
    for r in sorted(neg):
        trials=0
        for u in range(p//(4*r)+1,p//(2*r)+1):
            for h in divs(u*u):
                trials+=1
                assert (4*r*h+1)%(4*r*u-p)
        print('excluded from canonical D',p,r,trials)
    print('fresh prime',check(p,15,55),factorint((15*55-1)//4))
