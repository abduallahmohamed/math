"""Union bounds on congruence exits with periods supported on 2,3,5,37."""
from fractions import Fraction as F
from math import prod
from itertools import product
from sympy import divisors, primerange, isprime
S=(2,3,5,37)
C=[c for c in range(1,37) if pow(c,18,37)==36]
small=list(primerange(3,1024))
extra=list(primerange(1024,16384))
def smooth(limit,i=0):
    if i==4:
        yield ()
        return
    a=1
    while a<limit:
        for t in smooth((limit+a-1)//a,i+1):
            yield (a,)+t
        a*=S[i]

def factors(T):
    # Return exact divisors, or an upper bound for their number.
    z=T
    count=1
    for r in small:
        if z<r*r:break
        if z%r:continue
        e=1
        while z%r==0:
            z//=r
            e+=1
        count*=e
    if z.bit_length()<=49 or (z<2**64 and isprime(z)):
        return divisors(T),0
    for r in extra:
        if z%r:continue
        e=1
        while z%r==0:
            z//=r
            e+=1
        count*=e
    return (),count*2**((z.bit_length()-1)//14)

def fourth(c):
    # j=2r+1, u=2s+1, r+s odd. Sum over 3- and 5-powers by periods.
    total=F()
    for i,j in product(range(36), repeat=2):
        if (-15*9**i*25**j)%37!=c:continue
        A=F(3,2*9**i)/(1-F(1,9**36))-(F(1,2) if i==0 else 0)
        B=F(1,25**j)/(1-F(1,25**36))
        total+=A*B
    return total*(F(4,3)+F(5,111))*F(1369,1368)

def mass(limit):
    results={kind:{c:F() for c in C} for kind in ['f','Q','H']}
    err={kind:F() for kind in results}
    size=0
    L=256*81*125*37
    covered={c:set() for c in C}
    outer={c:F() for c in C}
    for x in smooth(limit):
        if x[3]==1:continue
        size+=1
        m=prod(x)
        den=max(1,x[0]//4)*max(1,2*(x[1]//9))*max(1,x[2]//5)*(x[3]//37)
        assert den*3330>=m
        def accept(p,kind):
            c=p%37
            if c not in results[kind]:return
            if (p-9)%min(4*x[0],16) or (x[1]>1 and (p%3!=1 or (x[1]>=9 and p%9==1))) or (x[2]>1 and p%5!=4):return
            results[kind][c]+=F(1,den)
            if L%(4*m)==0:covered[c].add((p%(4*m),4*m))
            else:outer[c]+=F(1,den)
        Z=[v for v in x if v>1]
        for groups in product(range(3),repeat=len(Z)):
            f=prod(z for z,i in zip(Z,groups) if i==0)
            if f%4!=3:continue
            a=prod(z for z,i in zip(Z,groups) if i==1)
            b=m//(a*f)
            p=-f+4*a*b*((a*f-b)*pow(4*a*a*b,-1,f)%f)
            accept(p,'f')
        for groups in product(range(2),repeat=len(Z)):
            a=prod(z for z,i in zip(Z,groups) if i==0)
            k=m//a
            if a>=k:continue
            ds,cap=factors(a+k) if (a+k)%2 else (divisors(a+k),0)
            err['Q']+=F(cap,den)
            for q in ds:
                if q%4==3:accept(-pow(q,-1,4*m),'Q')
        rad=prod(r for r,v in zip(S,x) if v>1)
        for g in divisors(rad//37):
            H=m*m//(37*g)
            ds,cap=factors(4*H+1)
            err['H']+=F(cap,2*den)
            for f in ds:
                if f%4==3:accept(-f,'H')
    print('periods',size,'error bounds',[(t,float(e)) for t,e in err.items()])
    print('c uncovered total other_resolved fourth upper_bound')
    for c in C:
        start=9+16*((4-9)*pow(16,-1,15)%15)
        start+=240*((c-start)*pow(240,-1,37)%37)
        surv=[u for u in range(start,L,8880) if u%9!=1]
        full=len(surv)
        for p,m in sorted(covered[c],key=lambda x:x[1]):
            surv=[u for u in surv if u%m!=p]
        assert full==7200
        bound=1-F(len(surv),full)+outer[c]+sum(err.values())+fourth(c)+F(4,100)+F(5,1000)
        if c in (6,8,14,18,22,31,32,35):
            assert not surv
            continue
        assert bound<F(83,100)
        print(c,len(surv),full,float(outer[c]),float(fourth(c)),float(bound))

def between():
    total=F()
    for x in smooth(2**86):
        if x[3]==1:continue
        m=prod(x)
        if m<2**34:continue
        den=max(1,x[0]//4)*max(1,2*(x[1]//9))*max(1,x[2]//5)*(x[3]//37)
        w=sum(t>1 for t in x)
        # Every partition contributes at most one f, or tau(a+k) Q's.

        cap=2*3**w
        Z=[v for v in x if v>1]
        for groups in product(range(2),repeat=len(Z)):
            a=prod(z for z,i in zip(Z,groups) if i==0)
            k=m//a
            if a>=k:continue
            z=a+k
            z//=z&-z
            u=1
            for r in small:
                if z%r:continue
                e=1
                while z%r==0:
                    z//=r
                    e+=1
                u*=e
            cap+=2*u*2**((z.bit_length()-1)//10)
        rad=prod(r for r,v in zip(S,x) if v>1)
        for g in divisors(rad//37):
            z=4*(m*m//(37*g))+1
            u=1
            for r in small:
                if z%r:continue
                e=1
                while z%r==0:
                    z//=r
                    e+=1
                u*=e
            cap+=u*2**((z.bit_length()-1)//10)
        total+=F(cap,2*den)
    assert total<F(4,100)
    print('between',float(total))
    tail=F(4*3330*320*91**3,90*2**43)
    assert tail<F(5,1000)
    print('tail at most',float(tail))

if __name__=='__main__':
    # Independent finite lower sums using the actual number of lifts at 3.
    direct={c:F() for c in C}
    for i,j in product(range(24),repeat=2):
        c=(-15*9**i*25**j)%37
        direct[c]+=F(1,max(1,2*(3**(2*i+1)//9))*25**j)
    for c in C:
        expected=direct[c]*(F(4,3)+F(5,111))*F(1369,1368)
        assert 0<=fourth(c)-expected<F(1,10**20)
    mass(2**34)
    between()
