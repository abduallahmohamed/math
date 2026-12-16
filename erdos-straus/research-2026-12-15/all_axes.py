"""Enumerate all sorted F1 and F2 parameter rows with two complementary cutoffs."""
from collections import Counter
from math import gcd,isqrt
from sympy import divisors,primerange,integer_nthroot
from dual import pairs
from progression import by_product
from inverse_lifts import check

def scan(p,T=None,H=None):
    if T is None:T=int(integer_nthroot(p**3,5)[0])
    if H is None:H=int(integer_nthroot(p,5)[0])
    assert 1<=T<p and H>=1
    S=int(integer_nthroot(p**2,5)[0])
    # First possible a or q above T, even allowing values not 3 mod 4.
    L=T+1
    U=(p+L)**2//(4*(L*L-1))
    out={1:{},2:{}}
    def keep(f,tag,q,A,B,C,D):
        if A>B:return
        assert min(q,A,B,C,D)>0 and q%4==3 and A+B==q*C
        assert 4*A*B*D==(p+q if f==1 else p*q+1)
        if f==2:check(p,q,A,B,C,D)
        out[f].setdefault((q,A,B,C,D),set()).add(tag)
    for q in range(3,S+1,4):
        for A,B,C,D in pairs(p,q,1):keep(1,'q',q,A,B,C,D)
    V=(p//(S+1)+1)//2
    for i in range(1,int(integer_nthroot(V,3)[0])+1):
        for j in range(i,isqrt(V//i)+1):
            for A,D in sorted({(i,j),(j,i)}):
                for q in divisors(p+4*A*A*D):
                    if q<=S or (p+q)%(4*A*D):continue
                    B=(p+q)//(4*A*D)
                    if (A+B)%q==0:keep(1,'AD',q,A,B,(A+B)//q,D)
            for A,C in sorted({(i,j),(j,i)}):
                for B in divisors(p*C+A):
                    if (A+B)%C:continue
                    q=(A+B)//C
                    if q>S and (p+q)%(4*A*B)==0:
                        keep(1,'AC',q,A,B,C,(p+q)//(4*A*B))
            for C,D in sorted({(i,j),(j,i)}):
                W=1+4*p*D*C*C
                for z in divisors(W):
                    if (z+1)%(4*C*D):continue
                    A=(z+1)//(4*C*D);B=(W//z+1)//(4*C*D)
                    q=(A+B)//C
                    if q>S:keep(1,'CD',q,A,B,C,D)
    for t in range(3,T+1,4):
        for A,B,C,D in pairs(p,t,2):keep(2,'q',t,A,B,C,D)
        N=(p+t)//4
        for A in divisors(N):
            for D in divisors(N//A):
                q,r=divmod(4*A*A*D+1,t)
                if r:continue
                C=N//(A*D)
                keep(2,'a',q,A,q*C-A,C,D)
    for C in range(1,H+1):
        for A in range(1,isqrt(p//(2*C))+1):
            for a in divisors(A*p+C):
                if a<=T or (p+a)%(4*A*C):continue
                B=(A*p+C)//a
                q=(A+B)//C
                if q>T:keep(2,'AC',q,A,B,C,(p+a)//(4*A*C))
    for C in range(1,isqrt(U)+1):
        cap=U//(C*C)
        if C<=H:cap=min(cap,isqrt(p//(2*C)))
        for D in range(1,cap+1):
            V=p*p+4*C*C*D
            for a in divisors(V):
                if a<=T or a>=p or (p+a)%(4*C*D):continue
                A=(p+a)//(4*C*D)
                B=(p+V//a)//(4*C*D)
                q=(A+B)//C
                if q>T:keep(2,'CD' if C<=H else 'tail',q,A,B,C,D)
    return out

def reference(p):
    return {1:{(q,A,B,C,D) for q in range(3,p,4)
               for A,B,C,D in pairs(p,q,1) if A<=B},2:by_product(p)}

if __name__=='__main__':
    counts=Counter(); sole={}; n=0
    for p in primerange(73,2200):
        if p%24!=1:continue
        n+=1
        R=reference(p)
        for t,h in [(None,None),(isqrt(p),1),(p//4,3)]:
            result=scan(p,t,h)
            for f,rows in result.items():
                assert set(rows)==R[f],(p,t,h,f,R[f]^set(rows))
                if t is not None:continue
                for row,axes in rows.items():
                    counts[f,tuple(sorted(axes))]+=1
                    if len(axes)==1:sole.setdefault((f,next(iter(axes))),(p,row))
    print(n,'primes with 3 choices of thresholds')
    for f in (1,2):print(f,sum(v for (family,_),v in counts.items() if family==f),'rows')
    print(sorted(counts.items()))
    for k,v in sorted(sole.items()):print(k,v)
    p=18433
    row=(623,118,4866,8,5)
    from sympy import isprime
    assert isprime(p) and p%24==1 and scan(p)[2][row]=={'tail'}
    print('tail',p,row)
    for p in (313,2833):
        T=int(integer_nthroot(p**3,5)[0])
        for h in ((5,7,10) if p==313 else (22,153)):
            assert pow(h,(p-1)//2,p)==p-1
            W=p*p+4*h
            candidates=[a for a in divisors(W) if a<=p and a%4==3]
            good=[a for a in candidates if (p+a)**2%(16*h)==0]
            assert bool(good)==(p==313 and h==5)
            print('square test',p,h,candidates,good)
    assert gcd(2833**2+4*22,2833**2+4*153)==131
    assert 131**5>2833**3 and pow(131,1416,2833)==2832
