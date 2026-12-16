"""Congruence rules for actual exits. All arithmetic is exact."""
from math import gcd, lcm
from sympy import divisors, factorint
from sympy.ntheory.modular import crt
from monotone_seed import check,step

def verify(p,f,Q):
    check(p,f,Q)
    H=(f*Q-1)//4
    r=min(factorint(H))
    assert step(p,(f+4*r,Q+4*r),r,1)==(f,Q)

def prescribe():
    # f=37h or k=37h. Require p = 57 at 2 and p = 4 away from 2,37.
    for c,h,a,b in [(13,3,5,46),(6,3,23,10),(19,51,61,62),
                    (2,67,382,13),(15,299,372,7),(5,11,96,1)]:
        e=37*h
        M=4*a*b*e
        A=M&-M
        B=M//(37*A)
        p,L=map(int,crt([max(32,A),37,lcm(3,B)],[57,c,4]))
        assert p%24==1 and gcd(a,b)==1 and (a*p+b)%e==0
        for v in (p+L,p+2*L):
            f=e if c!=5 else (a*v+b)//e
            assert (v+f)%(4*a*b)==(a*v+b)%f==0
            Q=(a+(a*v+b)//f)//b
            verify(v,f,Q)
        print('c',c,'f' if c!=5 else 'k',e,'a b',a,b,'2-part',A,'odd outside 37',B)

def rules(n):
    # Generate congruences of period 4n. Only include p = 1 mod 4.
    for a in divisors(n):
        b=n//a
        if gcd(a,b)!=1:continue
        for Q in divisors(a+b):
            if Q%4==3:
                yield -pow(Q,-1,4*n)%(4*n), ('Q',Q,a,b)
        if a%4==3:
            for x in divisors(b):
                y=b//x
                if gcd(x,y)>1:continue
                p=-a+4*b*((a*x-y)*pow(4*b*x,-1,a)%a)
                yield p%(4*n),('f',a,x,y)
    # H|n^2 with n its least square root multiple. Then H=n^2/g, g squarefree.
    rad=1
    for r in factorint(n):rad*=r
    for g in divisors(rad):
        H=n*n//g
        for f in divisors(4*H+1):
            if f%4==3:yield -f%(4*n),('H',f,(4*H+1)//f,H)

def construct(p,rule):
    kind,t,x,y=rule
    if kind=='f':
        f=t
        Q=(x+(x*p+y)//f)//y
    elif kind=='Q':
        Q=t
        s=(p*Q+1)//(4*x*y)
        f=(4*s*x*x+1)//Q
    else:f,Q=t,x
    verify(p,f,Q)
    return f,Q

def base():
    m=16*3*5*37
    found={}
    for n in divisors(m//4):
        if n%37:continue
        for u,rule in rules(n):
            c=u%37
            if pow(c,18,37)!=36 or (u-9)%gcd(4*n,16) or (u-4)%gcd(4*n,15):continue
            p=int(crt([16,15,37],[9,4,c])[0])
            assert p%(4*n)==u
            for v in (p+m,p+2*m):construct(v,rule)
            found.setdefault(c,{}).setdefault(rule[0],(n,rule))
    for c in sorted(found):print('base',c,found[c])
    return found

def ten():
    # c=5 via fixed H. Other nine via f, a, b. No extra 2,3,5 conditions.
    for c,f,a,b in [(2,2479,382,13),(5,143,0,0),(13,111,5,46),
                    (15,11063,372,7),(17,407,2,3),(19,1887,61,62),
                    (20,4847,98,1),(23,111,230,1),(24,3515,23,3),(29,703,14,1)]:
        n=4*37*49 if c==5 else 4*f*a*b
        B=n//gcd(n,8880)
        assert gcd(B,8880)==1
        p,L=map(int,crt([16,15,37,B],[9,4,c,4]))
        assert L%n==0
        for v in (p+L,p+2*L):
            if c==5:
                assert (v+143)%(4*37*49)==0 and 143*355==4*37*7**3+1
                verify(v,143,355)
            else:
                assert (v+f)%(4*a*b)==(a*v+b)%f==0
                construct(v,('f',f,a,b))
        print(c,'f',f,'a b',a,b,'extra modulus',B,factorint(B))

if __name__=='__main__':
    prescribe()
    assert sorted(base())==[6,8,14,18,22,31,32,35]
    ten()
