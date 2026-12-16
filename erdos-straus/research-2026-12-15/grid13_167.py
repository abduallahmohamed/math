"""Exact residue and large-prime tests on the narrow progression."""
from collections import Counter
from math import gcd
from sympy import divisors,factorint,isprime
from sympy.ntheory.modular import solve_congruence
from promotion import lucas
from monotone_seed import check,info,step

d=167
u=1638
L=1441440
U=divisors(u*u)
target={-pow(4*b,-1,d)%d:b for b in U if b%13==0}
assert len(target)==90 and 1 not in target
bad={r for r in range(1,d) if r not in target and r*r%d not in target}
P=sorted(4*u*r%d for r in bad)
assert len(bad)==39
print('p residues missed by the two whole powers',P)
def verify(p):
    lucas(p)
    assert p%L==1238161
    assert next(t for t in range(3,40,4) if pow(t,p//2,p)==p-1)==39
    return (p+d)//(4*u)
def win(p,f,Q):
    assert f%52==11 and Q%52==19
    assert step(p,(f+52,Q+52),13,1)==(f,Q)
    return check(p,f,Q)
for p in (66102961,982858801,1093849681):
    K=verify(p)
    hits=[b for b in divisors(K*K) if b%d in target]
    if not hits:
        assert p==1093849681 and isprime(K)
        print('no grid hit at 167',p,K,'other hit',win(p,153879,19))
    else:
        b=next((t for t in (K,K*K) if t in hits),hits[0])
        H=target[b%d]*b
        Q=(4*H+1)//d
        print('grid hit p,K,b,Q,den',p,K,b,Q,win(p,d,Q))
counts=Counter()
best=[]
R=sorted(bad-{1})
def walk(i,S,row):
    counts[len(row)]+=1
    if len(row)>=21:best.append(row)
    for j in range(i,len(R)):
        a=R[j]
        B=S|{a*r%d for r in S}|{a*a*r%d for r in S}
        if B.isdisjoint(target):walk(j,B,row+(a,))
walk(0,{1},())
assert best==[(43,)*16+(101,)*5]
assert pow(43,16,d)*pow(101,5,d)*4*u%d==14
print('avoiding multiset counts by size',[counts[i] for i in range(23)])
rigid=[]
for k in sorted(bad):
    S={r for r in bad if all(pow(r,i,d)*pow(k*pow(r,-1,d),j,d)%d not in target
                              for i in range(3) for j in range(3))}
    if S=={1,k}:
        assert k*k%d not in S
        rigid.append((4*u*k%d,k))
assert sorted(rigid)==[(40,31),(127,136)]
print('rigid (p,K) classes',sorted(rigid))

# Under full f=d miss and large K prime, simplify the earlier retention test.
miss={r for r in range(1,d) if all((4*b*pow(r,i,d)+1)%d for b in U for i in range(3))}
assert miss<=bad and len(miss)==37
print('additional successes off grid',sorted(4*u*r%d for r in bad-miss))
cand=sorted((4*u*r%d,t) for r in miss for t in U if (u*r+t)%d==0)
assert cand==[(40,324),(40,27378),(70,567),(156,3969)]
for residue,t in cand:
    f=d+4*t
    a=u*u//t
    z=gcd(220*a,13*f)
    print('p,t,f,a,gcd,remainder',residue,t,f,a,z,(189*a+2*u)%z)
    if t==27378:assert a%13 and not (2*u)%13
    elif t==3969:
        assert a==676 and gcd(a,13*f)==13
        assert gcd(4*u,f)==1 and (a*pow(4*u,-1,f)*334+2*u)%f==0
    else:assert (189*a+2*u)%z
for p in (83767540573794001,81877965493280881):
    K=verify(p)
    lucas(K)
    assert K>d*(d*d+1)*u*u and K%d in miss
    pairs=[]
    for t in U:
        if (u*K+t)%d:continue
        f=d+4*t
        c,e=divmod(u*u//t*K+2*u,f)
        if e or c%13:continue
        Q=(4*K*c+1)//d
        N,M,H,err,g=info(p,f,Q)
        assert M%K==0 and N*N==H*d*t
        den=check(p,f,Q)
        fs=4*den[1]-p
        assert win(p,fs,Q)==(den[1],den[0],den[2])
        pairs.append((f,Q))
    assert bool(pairs)==(p%167==156 and p%16043==167)
    print('large K grid retention p,K,p mod167,pairs',p,K,p%d,pairs)
assert info(81877965493280881,63,19)[2]==13*23
print('alternative without K',win(81877965493280881,63,19))
p=1093849681
K=verify(p)
assert K%d in miss and isprime(K)
for a,b in ((35,8),(8,35)):
    F=factorint(a*p+b)
    for r in F:lucas(int(r))
    assert not any((p+f)%(4*a*b)==0 for f in divisors(a*p+b))
    print('failed ratio',a,b,F)
D=(35*p+8)//13
assert isprime(D) and D>43**3*13**2
assert not any((p+f)%1120==0 for f in divisors(13))
assert D%1120==391 and (8*p+35)%1120==43
assert (43*1077)%1120==(559*169)%1120==391 and 559*517%1120==43
assert max(8*(48*35+8)*48*8//140,35*(48*8+8)*48//4)<D
