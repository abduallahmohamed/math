"""Which parameters and labels can use one of the 50 primes (p+c)/g?"""
from math import gcd,prod
from sympy import divisors,primerange,isprime,sqrt_mod
from sympy.ntheory.modular import crt
from fixed_d_axes import verify

def setup():
    L=prod(l**15 for l in primerange(3,54) if l not in (7,41))
    p0,M=map(int,crt([512,7,1681,L],[33,4,35,1]))
    cs={4*n*n//D for n in divisors(984) for D in divisors(n) if D<82}
    return p0,M,[(c,gcd(p0+c,M)) for c in sorted(cs)]

def q_rows(p,t,D):
    """Exact F2 rows with t | Q, sorted by the ratio factors."""
    assert t>2 and isprime(t) and D%t and p%4==1
    for a in sqrt_mod(-pow(4*D,-1,t),t,all_roots=True):
        for A in range(a,(2*p+1)//(4*D)+1,t):
            U=(4*A*A*D+1)//t
            for C in range(p//(4*A*D)+1,(p+U)//(4*A*D)+1):
                d=4*A*C*D-p
                j,r=divmod(U,d)
                if r:continue
                Q=t*j
                B=Q*C-A
                if A>B:continue
                row=Q,A,B,C,D
                verify(p,2,row)
                yield row

def constant_cases(p,M,cg,cutoff=None):
    # The three possible degeneracies, before and after their final tests.
    counts=[0,0,0]
    survivors=[[],[],[]]
    for c,g in cg:
        for W in divisors(c*g//4):
            for D in divisors(W):
                if cutoff is not None and D>=cutoff:break
                C=W//D
                r,rem=divmod(4*W*C,c)
                if rem:continue
                e=c+r
                counts[0]+=1
                if (p+e)%gcd(M,4*W)==0 and (p*p+4*W*C)%gcd(M,e)==0:
                    survivors[0].append((c,g,C,D,e))
        for e in divisors(c*g):
            if e>=c or e%4!=3:continue
            counts[1]+=1
            H=c*c//gcd(c-e,c*c)
            if (p+e)%gcd(M,4*H)==0:
                survivors[1].append((c,g,e))
        for d in divisors(g):
            if d>=c or d%4!=3:continue
            counts[2]+=1
            if g%(d*(c-d))==0:
                survivors[2].append((c,g,d))
    return counts,survivors

def square_sieve(p,M,cg):
    from sympy import jacobi_symbol
    extra=list(primerange(54,82))
    for l in extra:
        r=3 if l==73 else 1
        assert pow(r,(l-1)//2,l)==1 and M%l
        assert (r+47)%l and (7*r+1)%l and all((r+c)%l for c,g in cg)
    x,N=map(int,crt([M]+extra,[p]+[3 if l==73 else 1 for l in extra]))
    assert N%8==0 and all(N%q==0 for q in primerange(3,82))
    assert [D for D in range(1,82) if jacobi_symbol(D,x)==-1]==[41]
    remaining=[]
    for c,g in cg:
        assert N%(164*g)==0 and (x+c)%g==0
        t=(x+c)//g
        assert gcd(t,164)==1
        if jacobi_symbol(-41,t)==1:remaining.append(c)
    assert len(remaining)==19 and all(c%41 or c%1681==0 for c in remaining)
    print('refinement primes',extra,'remaining c at D=41',remaining)

def exceptional_ratio(p0,M,cg):
    counts,exceptions=constant_cases(p0,M,cg)
    c,g,C,D,e=164,1155,77,615,89099
    assert exceptions==[[(c,g,C,D,e)],[],[]]
    assert 4*C*D==c*g and e==139*641 and (e-c)*c==4*C*C*D
    assert M%(4*C*D)==0 and (p0+e)%(4*C*D)==0 and gcd(M,e)==1
    assert gcd(c,e)==1
    for l in (139,641):
        assert isprime(l) and (c+47)%l and (7*c+1)%l
        assert all((c+r)%l for r,_ in cg)
    P,H=map(int,crt([M,e],[p0,c]))
    for p in (P,P+H):
        t=(p+c)//g
        A,rem=divmod(t*(p+e-c),c*e)
        assert rem==0 and A%t==0
        B=(p+e)//(4*C*D)
        Q=(A+B)//C
        verify(p,2,(Q,B,A,C,D))
        assert 4*B*C*D-p==e and e*A==p*B+C
        wrong=A*D
        assert e*wrong!=p*B+C
    print('unrestricted constant cases',counts,'survivor',exceptions[0],'two exact substitutions')

def checks():
    from fixed_d_axes import scan
    from cofactor_obstruction import small_axes
    p0,M,cg=setup()
    assert len(cg)==50 and small_axes(p0,M)==(0,0)
    assert all(g%2==1 and c%4==0 and M%g==0 for c,g in cg)
    counts,exceptions=constant_cases(p0,M,cg,82)
    assert min(counts)>0 and not any(exceptions),exceptions
    print('constant cases before final tests',counts,'after',list(map(len,exceptions)))
    # Deliberately change the local data to exercise all three exceptions.
    assert all(constant_cases(5,1,[(4,3)])[1])
    exceptional_ratio(p0,M,cg)
    square_sieve(p0,M,cg)
    # Exact controls for the counting split, including composite t and both signs.
    branches=set()
    for p,t,c,row in [
            (73,3,2,(3,1,5,2,11)),
            (89,7,2,(7,3,4,1,13)),
            (89,55,21,(55,4,51,1,6)),
            (101,17,1,(51,23,28,1,2)),
            (101,17,18,(51,23,28,1,2))]:
        verify(p,2,row)
        Q,A,B,C,D=row
        assert Q%t==(p+c)%t==0
        j,g,d=Q//t,(p+c)//t,4*A*C*D-p
        H=j*(D*j*C*C-g)
        Y=2*A-Q*C
        assert (2*H*t+c*j)**2-D*H*(2*Y)**2==c*c*j*j+4*H
        assert ((d-c)**2+4*C*C*D)%t==0
        assert (p+d)**2==4*C*C*D*(t*j*d-1)
        branches.add((8*C*C*D>=t,(H>0)-(H<0)))
    print('counting controls (large C, sign of H)',sorted(branches))
    # A necessary exception in the version allowing D to grow.
    for p in [5,17,29,41]:
        c,d=4,3
        Q,D=(p+c)//3,(p+d)//4
        verify(p,2,(Q,1,Q-1,1,D))
        assert p+c==d*(c-d)*Q
    print('unbounded D identity at c=4, d=3 checked')
    # Sign and normalization check on an actual decomposition outside the CRT class.
    p,t,c,g=18701,107,24,175
    assert isprime(p) and isprime(t) and p==g*t-c and (c,g) in cg
    actual={row for D in range(1,82) for row in q_rows(p,t,D)}
    expected={row for row in scan(p)[2] if row[-1]<82 and row[0]%t==0}
    assert actual==expected=={(1819,24,23623,13,15)}
    for Q,A,B,C,D in actual:
        j=Q//t
        H=j*(D*j*C*C-g)
        Y=2*A-Q*C
        assert D*Y*Y==H*t*t+c*j*t-1
        assert (2*H*t+c*j)**2-D*H*(2*Y)**2==c*c*j*j+4*H
        print('root test and norm equation',p,t,(Q,A,B,C,D),'H',H)

if __name__=='__main__':checks()
