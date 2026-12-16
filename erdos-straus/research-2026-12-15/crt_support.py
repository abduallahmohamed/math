"""Finite tests with the p=1 condition outside a chosen support."""
from math import gcd,isqrt
from sympy import divisors
from sympy.ntheory.modular import crt

def d_candidates(R,D):
    for k in range(1,2*R//(4*D-1)+1):
        W=R*R+4*k*k*D
        for u in divisors(W):
            A,r=divmod(u+R,4*k*D)
            if r:continue
            C,r=divmod(W//u+R,4*k*D)
            if r:continue
            d=4*A*C*D-1
            if d%R:continue
            assert (A+C)%(d//R)==0
            yield A,C,d

def first_branch(p,S):
    for R in divisors(S):
        for D in range(1,82):
            for A,C,d in d_candidates(R,D):
                if gcd(d//R,S)==1 and (A+p*C)%R==0:
                    yield ('F1d',A,C,D,d)


def axes(D,U,P):
    # X D=t U and label m=P h where m=-1 mod 4t, h|1+4X^2D.
    for t in range(1,P):
        X,r=divmod(t*U,D)
        if r:continue
        for h in divisors(1+4*X*X*D):
            if (P*h+1)%(4*t)==0: yield X,P*h
    # t >= P.  (4tx-1)(4ty-P)=P(1+4X²D).
    Z=isqrt((P*D+4*P*U*U)//(9*D))
    for i in range(1,Z+1):
        for first,N in [(True,P*U*U+4*D*P*i*i),(False,P*P*U*U+4*D*i*i)]:
            for w in divisors(N):
                j,r=divmod(w+P*U*U,4*D*i)
                if r or j<i or (not first and j==i):continue
                x,y=(i,j) if first else (j,i)
                t,r=divmod(D*(P*x+y),w)
                if r or t<P:continue
                X,r=divmod(t*U,D)
                if r:continue
                m=4*t*x-1
                if m%P:continue
                assert (1+4*X*X*D)%(m//P)==0
                yield X,m

def residual(p,S=287,extra=1):
    for U0 in divisors(S):
        U=U0*extra
        for P in divisors(S//U0):
            for D in range(1,82):
                if gcd(P,D)>1:continue
                for X,m in axes(D,U,P):
                    n=X*D
                    if (n//U0)%7==0 or (n//U0)%41==0:continue
                    if extra==1 and n%16==0:continue
                    if extra!=1 and (n&-n)!=extra*8:continue
                    if gcd(m,4*n)>1:continue
                    if (p+m)%U0 or (p+m)%(4*(n&-n)):continue
                    if P==1:
                        yield 'F2A',X,D,m
                    if gcd(m//P,S)>1:continue
                    if (p+4*X*X*D)%P==0:yield 'F1Q',X,D,m
                    if (p*p+4*X*X*D)%P==0:yield 'F2C',X,D,m

def controls():
    from fixed_d_axes import verify
    # Five residues give smaller rows on a single split by 7.
    for j,(a,c,D) in {1:(6,1,12),3:(1,2,1),5:(2,1,1),6:(1,1,2)}.items():
        p=int(crt([7,3936],[j,1921])[0])
        d=4*a*c*D-1
        assert ('F1d',a,c,D,d) in first_branch(p,287)
        assert (3936*7)%d==0
        for z in [p,p+3936*7]:
            b=(a+z*c)//d
            verify(z,1,((a+b)//c,a,b,c,D))
    p=int(crt([7,3936],[2,1921])[0])
    assert (p+47)%1148==0 and (3936*7)%1148==0
    for z in [p,p+3936*7]:
        c=(z+47)//1148
        verify(z,2,(171,7,171*c-7,c,41))
    # A further split with 47 in L admits the C-constant form as well.
    r=int(crt([7,41,512],[2,35,33])[0])
    example=set(residual(r))
    assert {('F2A',7,41,47),('F2C',7,41,47)}<=example
    z=int(crt([7,41,512,3*47],[2,35,33,1])[0])
    for p in [z,z+287*512*3*47]:
        a=(p+47)//1148
        b=(p*a+7)//47
        verify(p,2,((a+b)//7,a,b,7,41))
    assert ('F1Q',16,35,1599) in residual(17665,extra=2)
    for j in (0,1):
        p=3544321+3581760*j
        assert p%3936==1921 and p%7==4 and p%64==1
        verify(p,1,(1599,16,1583+1599*j,1+j,35))
    # A 7-adic lift exercises D=41 in F1Q.
    r=int(crt([49,41,512],[32,35,33])[0])
    assert (539+r)%164==0 and (r+164)%49==0
    assert (1+164)%11==0 and 539==49*11
    assert (1,539) in axes(41,41,49)
    print('controls: five classes mod 7, all four forms, F1Q D=41 at 32 mod 49')

def step_bound(p):
    from fixed_d_axes import rows,verify,scan,isprime
    from sympy import factorint
    assert isprime(p) and p%3936==1921
    alt=scan(p)
    options=[]
    for f in (1,2):
        distinct={r for D in range(1,82) for _,r in rows(p,D,f)}
        assert distinct=={r for r in alt[f] if r[-1]<82}
        print(p,'F'+str(f),'distinct sorted rows',len(distinct))
        for r in distinct:
            verify(p,f,r)
            q,a,b,c,D=r
            for A in (a,b):
                d=4*A*c*D-(1 if f==1 else p)
                for K in ((4*A*D*q,d) if f==1 else (4*A*D,4*c*D*d)):
                    k=K//gcd(K,3936)
                    options.append((max(factorint(k),default=1),k,K,f,A,r))
    print(p,'options',len(options),'min largest prime factor',min(options),'min index',min(x[1] for x in options))
    return len(options),min(options)[0],min(x[1] for x in options)

def lifted_41():
    """Find all possible p modulo 41² when the added factor divides XD."""
    from fixed_d_axes import verify
    from math import lcm
    hits=set()
    for E in (1,2,4,8,16):
        for u,P in [(1,1),(1,7),(7,1)]:
            for X,m in axes(41,E*u*1681,P):
                n=X*41
                if gcd(n//(u*1681),287)>1:continue
                if max(1,(n&-n)//8)!=E:continue
                if (m+33)%(4*(n&-n)) or (m+35)%41 or (m+4)%u:continue
                if P==7:
                    if (m//P)%7==0:continue
                    if all((a+4*X*X*41)%7 for a in [4,16]):continue
                hits.add((-m%1681,X,m,P))
    assert hits=={(281,164,13167,1),(1511,4346,304431,1),(1675,235504,791833375,1)}
    for r,A,m,P in sorted(hits):
        n=41*A
        L=lcm(3,n//(n&-n)//1681)
        assert gcd(L,2*287)==1
        M=512*7*1681*L
        p=int(crt([512,7,1681,L],[33,4,r,1])[0])
        q,rem=divmod(1+4*A*n,m)
        assert not rem and (p+m)%(4*n)==M%(4*n)==0
        for z in (p,p+M):
            c=(z+m)//(4*n)
            b=q*c-A
            verify(z,2,(q,min(A,b),max(A,b),c,41))
        print('41 squared lift',r,'F2A',A,'d',m,'Q',q,'L',L)
    assert (-pow(7,-1,1681))%1681==240 and all(r!=240 for r,*_ in hits)
    print('uncovered lifts at 41 squared',41-len({r for r,*_ in hits}))

if __name__=='__main__':
    controls()
    p=int(crt([512,7,41],[33,4,35])[0])
    assert p==81953
    assert not list(first_branch(p,287))
    print('F1d: no survivors')
    for e in (1,2,4,8,16):
        survivors=list(residual(p,extra=e))
        assert not survivors,survivors
        print('E',e,'F1Q F2A F2C: no survivors')
    assert step_bound(1037089)==(224,19,19)
    assert step_bound(5886241)==(264,19,31)
    lifted_41()
