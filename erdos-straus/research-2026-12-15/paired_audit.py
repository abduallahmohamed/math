"""Reconstruct the smallest squares, lifted witnesses and local counting checks."""
from math import gcd, isqrt
from fractions import Fraction as F
from pathlib import Path
from sympy import divisors,primerange
from sympy.ntheory.modular import crt
from shared13 import L,base
from reuse143 import five
from d143 import ds,factors64
from dual import dual

def verify(p,d,q):
    h=(d*q-1)//52
    u=(p+d)//52
    n=gcd(u,h)
    A=h//n
    C=u//n
    B=q*C-A
    assert d%52==19 and q%52==11 and 52*h+1==d*q and u*u%h==0
    assert n%A==0 and gcd(A,C)==1 and A<C
    D=13*(n//A)
    assert dual(p,A,B,C,D)[:2]==(q,d)
    m=52*n
    assert (-p)%m==d%m and -pow(p,-1,m)%m==q%m
    assert (d//m)+(q//m)==A//min(d,q)
    assert (d//m)*(q//m)==0
    return n,A,B,C,D

def least(p,s):
    for n in range(1,s//52+1):
        m=52*n
        d=-p%m
        q=pow(d,-1,m)
        A=(d*q-1)//m
        if n%A==0:
            assert A*(n//A)==n and max(d,q)<=s
            return n
    return 0

def audit():
    reps=sorted(int(crt([L,19],[b,t])[0]) for b in base for t in base[b])
    assert reps==list(map(int,Path('paired_starts.txt').read_text().split()))
    records=[tuple(map(int,x.split())) for x in Path('paired_bound.log').read_text().splitlines()]
    assert len(records)==len({x[0] for x in records})==97
    assert max(x[0] for x in records)<250000*19*L
    # All d before the alleged minimum require a complete divisor check.
    entries=[(p,d,r) for p,_,_,_,r in records for d in range(71,r+1,52)]
    counts={p:[] for p,*_ in records}
    for (p,d,r),f in zip(entries,factors64([(p+d)//52 for p,d,_ in entries])):
        for h in ds(f+f):
            q,s=divmod(52*h+1,d)
            if not s and q<=r:counts[p].append((d,q))
    for p,s,d,q,r in records:
        five(p)
        assert s==isqrt(p) and r==max(d,q)<=s
        assert (d,q) in counts[p] and all(max(*z)==r for z in counts[p])
        assert least(p,s)
        verify(p,d,q)
    row=max(records,key=lambda t:F(t[-1]**2,t[0]))
    print('certified primes, d checks, worst p floor-root d Q radius',len(records),len(entries),*row)
    p,s,d,q,r=row
    assert r*52>s and r*41<=s

def lift_list(p):
    five(p)
    s=isqrt(p)
    assert not least(p,s)
    found=[]
    for n in range(1,s//52+1):
        m=52*n
        d0=-p%m
        q0=pow(d0,-1,m)
        a0=(d0*q0-1)//m
        if a0>n:continue
        for a in divisors(n):
            if a<a0:continue
            for d in [d0,(m*a+1)//q0]:
                q,r=divmod(m*a+1,d)
                if r or d%m!=d0 or q%m!=q0:continue
                if (d,q)!=(d0,q0) and (d!=d0 and q!=q0):continue
                assert a>=min(d,q)
                assert (q//m+d//m)==a//min(d,q)
                if max(d,q)<=s: assert (a//min(d,q))**2*(n//a)*min(d,q)<s//52
                found.append((n,d,q,a))
    found=sorted(set(found))
    inside=[t for t in found if max(t[1:3])<=s]
    for n,d,q,a in inside:
        assert (p+d)%(52*n)==0 and (p*q+1)%(52*n)==0
        C=(p+d)//(52*n)
        assert dual(p,a,q*C-a,C,13*(n//a))[:2]==(q,d)
        verify(p,d,q)
    print('restricted p floor-root N, lifts, inside',p,s,s//52,len(found),inside)
    if p==55829143082161:
        assert inside==[(45227,2821279,531,637)] and len(found)==4
        print('all candidates',found)
        print('canonical n A B C D',*verify(p,2821279,531))
    return min((a//min(d,q) for n,d,q,a in inside),default=2**64-1)

def check_probabilities():
    # The two sets are disjoint. In the second count a product with both
    # factors zero contributes one mark, not two.
    for r in primerange(3,48):
        for a,b in [(1,1),(1,2),(2,5),(3,7)]:
            if a*b%r==0:continue
            residues=[(d*(b*q-a))%r for d in range(r) for q in range(r)]
            assert residues.count(b%r)==r-1 and residues.count(0)==2*r-1
            assert len({0,-b*pow(a,-1,r)%r})==2
    # Logarithm margins by rational lower and upper series bounds.
    def log_bounds(x):
        t=(x-1)/(x+1)
        assert 0<t<1
        s=sum(2*t**(2*j+1)/(2*j+1) for j in range(20))
        return s,s+2*t**41/(41*(1-t*t))
    lam=F('1.992')
    up=1-lam+lam*log_bounds(lam)[0]
    low=2-lam-lam*log_bounds(2/lam)[1]
    assert up>F('.3807') and low>F('.000016')
    print('rate lower bounds',float(up),float(low))

def cofactor_checks():
    # Two disjoint curves, excluding primes dividing either coefficient.
    for r in primerange(3,48):
        for x,y in [(1,2),(2,18),(13,21)]:
            if x*y%r==0:continue
            a={(d,q) for d in range(r) for q in range(r) if (d*q-1)%r==0}
            b={(d,q) for d in range(r) for q in range(r) if (d*(y*q-x)-y)%r==0}
            assert len(a)==len(b)==r-1 and not a&b
    p,d,q=40177,71,63
    verify(p,d,q)
    h=(d*q-1)//52
    r,y=43,18
    x=h//r
    assert (p+d)//52==r*y and y<r and h==r*x and x<y and d*(q*y-x)==p*x+y
    for p,d,q,side,r in [(430206048721,13591,63,0,502441),(169807029841,2411,2663,1,105645203)]:
        n=(p+d if not side else p*q+1)//52
        h=(d*q-1)//52
        assert n%r==0 and n//r<r and h%r and (n//r)**2%h==0
    # Root averaging over a full period, including singular coefficients.
    for g in range(1,81):
        assert sum((52*a*a*e+1)%g==0 for a in range(g) for e in range(g))<=g
    # Rational upper bounds for the two square-root terms in the new weight.
    assert 2*F(11,20)**3<F(578,1000)**2
    assert 2*F(9,20)**3/F(6,5)<F(390,1000)**2
    assert F(3,8)<F(613,1000)**2 and F(5,54)<F(305,1000)**2
    assert 578+390<1000 and 613+305+50<1000
    print('cofactor branches, local counts, root averaging and weight bounds verified')

def unrestricted():
    from dual import pairs
    def cell(p,d,q):
        n,m,h=(p+d)//4,(p*q+1)//4,(d*q-1)//4
        assert m==q*n-h and gcd(q,h)==1
        assert (n*n%h==0)==(n*m%h==0)
        if n*n%h:return None
        y=n*m//h
        assert F(4,p)==F(1,n)+F(1,y)+F(1,p*m)
        return n,y,p*m
    for p,R in [(73,7),(241,23)]:
        hits=[(max(d,q),d,q,cell(p,d,q)) for d in range(3,24,4) for q in range(3,24,4) if cell(p,d,q)]
        assert min(hits)[0]==R
        print('unrestricted',p,min(hits))
    assert next(pairs(241,11,1),None)
    p=169807029841
    hits=[]
    for d in range(19,2664,52):
        for q in range(11,2664,52):
            k=((d*q-1)//52)//gcd((d*q-1)//52,((p+d)//52)**2)
            assert bool(cell(p,d,q))==(k in (1,13))
            if k in (1,13):hits.append((max(d,q),d,q,k))
    assert min(hits)==(219,71,219,13)
    assert min(x for x in hits if x[-1]==1)==(2663,2411,2663,1)
    assert dual(p,13,31093427705,141979122,23)[:2]==(219,71)
    print('same two progressions, minimum with and without 13 dividing D',2663,219)

if __name__=='__main__':
    audit()
    assert lift_list(55829143082161)==1
    for line in Path('least_only.log').read_text().splitlines():
        if not line.startswith('lift '):continue
        p,k,i,t=map(int,line.split()[1:])
        if p!=55829143082161:assert lift_list(p)==t
    check_probabilities()
    cofactor_checks()
    unrestricted()
