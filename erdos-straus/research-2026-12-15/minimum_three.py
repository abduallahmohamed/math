"""Audit the simultaneous divisor tests at minimum D including nonprimitive rows."""
from collections import Counter
from math import gcd, isqrt
from sympy import divisors, factorint, primerange
from all_axes import scan,reference
def labels(p,r):
    f,q,A,B,C,D=r
    e=1 if f==1 else p
    return [(q,A,B),(4*A*C*D-e,A,C),(4*B*C*D-e,B,C)]

def primitive(r):
    return gcd(r[2],r[3])==1

def transfer(p,r,i,x,y):
    f,q,A,B,C,D=r
    m,X,Y=labels(p,r)[i]
    assert (x-y)%m==0 and gcd(x,y)==1 and D%(x*y)==0
    if i==0:
        A*=x;B*=y;C=(A+B)//m
    else:
        if i==2:A,B=B,A
        A*=x;C*=y
        B=(A+p*C if f==1 else p*A+C)//m
        q=(A+B)//C
    D//=x*y
    assert A+B==q*C and 4*A*B*D==(p+q if f==1 else p*q+1)
    g=gcd(A,B)
    assert C%g==0
    return (f,q,min(A,B)//g,max(A,B)//g,C//g,D*g*g)

def unique(S,m):
    return len({v%m for v in S})==len(S)

def chain(K,m):
    L=[1]
    for r,e in sorted(factorint(K).items()):
        for _ in range(e):
            if (L[-1]*r)**2>m:return L
            L.append(L[-1]*r)
    return L

def main():
    n=Counter();examples={}
    for p in primerange(73,3600):
        if p%24!=1:continue
        R={(f,)+r for f,rows in scan(p).items() for r in rows}
        for f in (1,2):
            family=[r for r in R if r[0]==f]
            if not family:continue
            v=min(r[-1] for r in family)
            for r in family:
                if r[-1]!=v:continue
                n['family minima']+=1
                for m,X,Y in labels(p,r):
                    U=divisors(v)
                    assert unique(U,m)
                    for b in divisors(Y):
                        for c in divisors(X):
                            for u in U:
                                for w in U:
                                    if gcd(u,w)!=1 or (b*u-c*w)%m:continue
                                    assert u*w<=b*c
                                    if b*c*max(b,c)<=m:assert b*u==c*w
                                    if b*u!=c*w:n['unequal weighted']+=1
        for prim in (False,True):
            domain={r for r in R if not prim or primitive(r)}
            D=min(r[-1] for r in domain)
            best={r for r in domain if r[-1]==D}
            for r in sorted(best):
                f,q,A,B,C,D=r
                n['primitive' if prim else 'all']+=1
                if not prim:
                    assert all(e==1 for e in factorint(D).values())
                    if not primitive(r):n['nonprimitive']+=1
                if D>1 and len(factorint(D))>=2:examples.setdefault(('composite',prim),(p,r))
                for i,(m,X,Y) in enumerate(labels(p,r)):
                    assert m%4==3 and gcd(m,X*Y*D)==1
                    S=divisors(D)
                    assert unique(S,m)
                    if prim:continue
                    for x in S:
                        for y in S:
                            if gcd(x,y)!=1:continue
                            if (x+y)%m==0:
                                assert x*y<=X*Y and (i==0 or (i==1 and f==2))
                                examples.setdefault(('opposite',i),(p,r,m,x,y))
                                n['opposite']+=1
                    for Y0 in (X,Y):
                        for b in divisors(Y0):
                            if b==1:continue
                            for x in S:
                                for y in S:
                                    if gcd(x,y)==1 and (b*x-y)%m==0:
                                        assert x*y<=b
                            if b*b<=m or b==3 or (b==2 and m>3):
                                if len(factorint(b))==1:
                                    assert unique(divisors(b*D),m)
                                    n['prime powers']+=1
                        L=chain(Y0,m)
                        if len(L)>1:
                            assert unique({b*x for b in L for x in S},m)
                            n['chains']+=1
                    if f==2:assert (p*p-1)%(4*A*B) and all((p-1)%(4*t) for t in (A*C,B*C))
        for r in sorted(R):
            if not primitive(r):continue
            for i,(m,X,Y) in enumerate(labels(p,r)):
                T={}
                for v in divisors(r[-1]):
                    if v%m in T:
                        u=T[v%m];g=gcd(u,v)
                        x,y=u//g,v//g
                        new=[transfer(p,r,i,a,b) for a,b in [(x,y),(y,x)]]
                        assert all(t in R for t in new)
                        assert min(t[-1] for t in new)<r[-1]
                        n['transfers']+=1
                        examples.setdefault(('transfer',i),(p,r,x,y,new))
                        break
                    T[v%m]=v
    for p in (1777,4801):
        R=reference(p)
        assert all(set(scan(p)[f])==R[f] for f in R)
        minima=tuple(min(r[-1] for r in R[f]) for f in (1,2))
        print('family minima',p,minima)
        if p==1777:
            assert minima==(2,5) and (15,1,224,15,2) in R[1]
            assert not unique(divisors(8*2),15)
        if p==4801:
            assert minima==(1,14)
            for r in sorted(R[2]):
                if r[-1]==14:
                    print('composite family minimum',r)
                    for m,X,Y in labels(p,(2,)+r):assert unique(divisors(14),m)
    assert n['transfers'] and n['nonprimitive'] and n['unequal weighted']
    print(sorted(n.items()))
    for tag,ex in sorted(examples.items()):print(tag,ex)
if __name__=='__main__':main()
