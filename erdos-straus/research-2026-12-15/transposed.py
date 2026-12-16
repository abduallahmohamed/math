"""Search transposed pairs and check both arithmetic targets."""
from math import gcd
from sympy import divisors,factorint,isprime
from mutual_cube import neg
from dual import pairs

def orientations(n):
    for s in divisors(n):
        for A in divisors(s):
            C=s//A
            if gcd(A,C)==1:yield A,C

def targets(p,A,C):
    m=4*A*C
    for d in divisors(A*p+C):
        for f,e in [(1,1),(2,p)]:
            if (d+e)%m==0:yield d,f

def example(p,n):
    for A,C in orientations(n):
        for d,f in targets(p,A,C):return A,C,d,f

def residue_set(W,m):
    R={1}
    for l,e in factorint(W).items():
        for _ in range(e):R|={r*l%m for r in R}
    return R

def reconstruct(p,A,C,d,f):
    B=(A*p+C)//d
    D=(d+(1 if f==1 else p))//(4*A*C)
    X,Z=(C,A) if f==1 else (A,C)
    assert d*B==A*p+C and (X+B)%Z==0
    q=(X+B)//Z
    assert 4*X*B*D==(p+q if f==1 else p*q+1)
    assert min(X,B,Z,D)>0 and q%4==3
    return q,X,B,Z,D

def audit_dickson():
    from math import lcm,prod
    from sympy import primerange
    r=9283;p=120*r+1;h=60*r+1
    primes=list(primerange(2,84))
    rows=[]
    for A,C in orientations(240):
        W=A*p+C
        g=prod(l**e for l,e in factorint(W).items() if l<=83)
        rows.append((A,C,g,W//g))
    M=960*prod(primes)*lcm(*(g for A,C,g,b in rows))
    forms={(M,r),(120*M,p),(60*M,h)}
    n=0
    for A,C,g,b in rows:
        m=4*A*C
        slope=120*A*M//g
        assert slope*g==120*A*M and slope%m==0 and 120*M%m==0
        forms.add((slope,b))
        for v in divisors(g):
            for d in (v,v*b):
                assert (d+1)%m and (d+p)%m
                n+=1
    assert len(rows)==81 and len(forms)==83 and n==602
    for a,b in forms:
        assert all(a%l==0 and b%l!=0 for l in primes)
        assert all(l<=83 for l in factorint(a))
        assert gcd(a,b)==1
    assert len({(a,b) for a,b in forms})<89
    print('M',M,'pairs',len(rows),'distinct forms',len(forms),'residues checked',n)
    print('smooth parts', [g for A,C,g,b in rows])
    real=[(A,C,d,f) for A,C,g,b in rows for d,f in targets(p,A,C)]
    assert (1,12,1631,1) in real
    print('seed hits',real)
    assert p%3420==2461 and (120*M)%3420==0
    for P in (2461,p,p+120*M):
        assert (P*P-1)%9!=0 and (P+9)%95==0 and (P+95)%36==0
        row=reconstruct(P,1,9,95,2)
        j=(P-2461)//3420
        assert row==(3+4*j,1,26+36*j,9,71+95*j)
    print('outside restriction',2461,3420,1,9,95)

def gluing(p,s,d,e):
    assert e in (1,p) and (d+e)%(4*s)==0 and gcd(d,s)==1
    direct=set()
    for t in divisors(s*s):
        if (p*t+s)%d:continue
        g=gcd(t,s);A=t//g;C=s//g
        E=g//A
        assert s==A*C*E and t==A*A*E and (A*p+C)%d==0
        q,X,B,Z,D=reconstruct(p,A,C,d,1 if e==1 else 2)
        assert D%E==0
        direct.add((A,C,E))
    reduced={(A,C,s//(A*C)) for A,C in orientations(s) if (A*p+C)%d==0}
    assert direct==reduced
    return sorted(direct)

if __name__=='__main__':
    p=6673097209
    assert isprime(p) and p%24==1
    n=(p-1)//4
    print('aligned prime',p,'index factors',factorint(n))
    num=total=0
    for A,C in orientations(n):
        m=4*A*C
        R=residue_set(A*p+C,m)
        assert m-1 not in R and not list(targets(p,A,C))
        num+=1;total+=len(R)
    assert (num,total)==(243,5090)
    print('ordered pairs',num,'total distinct residue counts',total)
    for A,C,d,f in [(4,1,151,2),(1,10,7079,1)]:
        assert (p*p-1)%(4*A*C)==0 and (d,f) in targets(p,A,C)
        print('extended positive',A,C,d,f,reconstruct(p,A,C,d,f))
    p=1201
    assert isprime(p) and (p-1)%80==0
    W,V=p+20,20*p+1
    assert gcd(W,V)==3 and not neg(p,3)
    assert all(neg(p,t) for t in [11,37,17,157])
    assert all(not list(targets(p,A,C)) for A,C in [(1,20),(20,1)])
    print('disjoint negatives',p,factorint(W),factorint(V))
    p=577;W=p+12;V=12*p+1
    assert isprime(p) and (p-1)%48==0 and gcd(W,V)==1
    assert [d for d in divisors(W*V) if (d+1)%48==0]==[95]
    assert neg(p,95) and neg(p,14) and (p+95)//48==14
    assert not any(any(pairs(p,95,f)) for f in (1,2,6))
    assert not gluing(p,12,95,p)
    print('mixed failure',p,95,'required t mod 95',-12*pow(p,-1,95)%95)
    assert gluing(73,4,15,1)==[(1,2,2)]
    assert not any((A*73+C)%15==0 for A,C in [(1,4),(4,1)])
    print('smaller index',gluing(73,4,15,1))
    audit_dickson()
