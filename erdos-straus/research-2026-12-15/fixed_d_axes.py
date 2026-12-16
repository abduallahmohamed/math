"""Exact sorted F1 and F2 enumeration using one fixed D and three short scans."""
from math import isqrt
from collections import Counter
from sympy import divisors,integer_nthroot,primerange,isprime
from mutual_cube import neg
from all_axes import scan

def residue_scan(upper,res,step):
    yield from range(res%step,upper+1,step)

def rows(p,D,f,T=None):
    assert 0<2*D<p and f in (1,2)
    if f==2 and not neg(p,D):return
    M=4*D
    if T is None:
        T=int(integer_nthroot(p*D,3)[0] if f==1 else integer_nthroot(p*p*D,4)[0])
    assert 1<=T<p
    s=-p if f==1 else -pow(p,-1,M)
    for q in residue_scan(T,s,M):
        W=(p+q if f==1 else p*q+1)//M
        for A in divisors(W):
            B=W//A
            if B<A:break
            if (A+B)%q==0:yield 'q',(q,A,B,(A+B)//q,D)
    L=T+1
    if f==1:
        cap=isqrt((p+L)//(2*D*L))
        for A in range(1,cap+1):
            for q in divisors(p+M*A*A):
                if q<=T or (p+q)%(M*A):continue
                B=(p+q)//(M*A)
                if B>=A:yield 'A',(q,A,B,(A+B)//q,D)
    else:
        for d in residue_scan(T,-p,M):
            W=(p+d)//M
            for A in divisors(W):
                q,r=divmod(1+M*A*A,d)
                if r or q<=T:continue
                C=W//A;B=q*C-A
                if B>=A:yield 'd',(q,A,B,C,D)
        cap=isqrt((p+L)**2//(M*(L*L-1)))
    x,y=(1,p) if f==1 else (p,1)
    for C in range(1,cap+1):
        V=x*x+M*y*C*C
        for d in divisors(V):
            if d*d>V:break
            if (f==2 and d<=T) or (x+d)%(M*C):continue
            A=(x+d)//(M*C);B=(x+V//d)//(M*C)
            q=(A+B)//C
            if q>T:yield 'C',(q,A,B,C,D)

def verify(p,f,row):
    q,A,B,C,D=row
    assert A<=B and min(row)>0 and q%4==3 and q*C==A+B
    assert 4*A*B*D==(p+q if f==1 else p*q+1)

def bridge(p,A,D):
    m=4*A*D
    return tuple({d for d in divisors(n+4*A*A*D) if (d+p)%m==0} for n in (p,1))

if __name__=='__main__':
    count=Counter();branches=Counter();exclusive={}
    for p in [p for p in primerange(73,1100) if p%24==1]+[1777,3361,4801]:
        R=scan(p)
        for f in (1,2):
            ref={}
            for r in R[f]:ref.setdefault(r[-1],set()).add(r)
            for D in sorted(set(range(1,13))|set(ref)):
                seen={}
                for tag,r in rows(p,D,f):
                    verify(p,f,r)
                    seen.setdefault(r,set()).add(tag)
                expect=ref.get(D,set())
                assert set(seen)==expect
                assert {r for _,r in rows(p,D,f,isqrt(p))}==expect
                count[f,bool(seen)]+=1
                for r,tags in seen.items():
                    branches[f,tuple(sorted(tags))]+=1
                    if len(tags)==1:exclusive.setdefault((f,next(iter(tags))),(p,r))
        if p in (1033,1777,3361,4801):
            print(p,'minimum D',tuple(min(r[-1] for r in R[f]) for f in (1,2)))
    print('fixed tests',sorted(count.items()))
    print('branches',sorted(branches.items()))
    for key,v in sorted(exclusive.items()):print('exclusive',key,v)
    assert len(exclusive)==6
    for p in (1033,1777):
        F,G=bridge(p,1,5)
        print('bridge',p,sorted(F),sorted(G))
        assert F&G=={d for d in F|G if (p-1)%d==0}
        assert bool(F&G)==(p==1777)
    # Explicit two-factorization threshold, including empty and nonempty cases.
    large=Counter()
    for p in primerange(73,550):
        if p%24!=1:continue
        R=scan(p)
        for D in range(1,(p+1)//2):
            if 16*D**3<p*p:continue
            a=(-p)%(4*D);b=(-pow(p,-1,4*D))%(4*D)
            for f in (1,2):
                expected={r for r in R[f] if r[-1]==D}
                actual={r for tag,r in rows(p,D,f,min(4*D,p-1)) if tag in ('q','d')}
                assert expected==actual
                for q,A,B,C,E in expected:
                    assert (q==a if f==1 else (q==b or 4*A*C*D-p==a))
                large[f,bool(expected)]+=1
    print('two-target controls',sorted(large.items()))
    # Reverse-construct a row with D=6, then check smaller squarefree D.
    smaller=Counter()
    for k in range(907,4001):
        p=552*k-47
        if not isprime(p):continue
        verify(p,1,(23,1,23*k-1,k,6))
        if neg(p,7):
            A,D={3:(1,1),5:(2,1),6:(1,2)}[p%7]
            B=(p+7)//(4*A*D)
            verify(p,1,(7,A,B,(A+B)//7,D))
            smaller['7']+=1
            continue
        for D in (1,2,3,5):
            hit=next(rows(p,D,1),None)
            if hit:
                verify(p,1,hit[1])
                smaller['D'+str(D)]+=1
                break
        else:raise AssertionError(p)
    print('smaller witnesses than constructed 6',sorted(smaller.items()))
