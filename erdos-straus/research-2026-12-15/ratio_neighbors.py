"""Finite part of a conditional obstruction to ab | p^2-1.
No simultaneous-prime assertion is made or tested here.
"""
from math import gcd,prod
from sympy import divisors, factorint, primerange, jacobi_symbol
from sympy.ntheory.modular import crt
from monotone_seed import check,info,step
from promotion import lucas

def first(p):
    A=(p-1)//16
    for d in divisors(A):
        for b in divisors(8*d):
            if (p+2*b*b)%(16*d-1)==0:
                return d,b
def lift(p):
    for d in divisors(1155):
        for b in divisors(8*d):
            a=8*d//b
            for f in divisors(a*p+b):
                if (p+f)%(32*d)==0:
                    H=a*((p+f)//4)//b
                    Q=(4*H+1)//f
                    assert H==info(p,f,Q)[2]
                    check(p,f,Q)
                    return d,a,b,f,Q

for p in [1093849681,81877965493280881]:
    lucas(p)
    assert p%1441440==1238161
    print('actual p, first (d,b), lifted (d,a,b,f,Q)',p,first(p),lift(p))
assert first(p) is None and lift(p)
p=1093849681
assert info(p,55,15515607)[3]>0
assert step(p,(55,15515607),2,1)==(47,15515599)
print('legal exit denominators',check(p,47,15515599))

pairs=[(a,t//a) for t in divisors(36960) for a in divisors(t)]
forms=set(pairs)|{(1,0),(1,-1),(1,1),(1,167)}
labels=[4*d-1 for d in divisors(4620)]
rows={(1,f) for f in labels}|{(f,1) for f in labels}
forms.update(rows)
assert len(pairs)==1701 and len(forms)<1800
S=set(primerange(2,1801))
for a,b in forms:
    S.update(factorint(9*a+b))
    S.update(factorint(a))
    if b: S.update(factorint(abs(b)))
ell=10016801
lucas(ell)
assert ell>36960*271 and ell not in S
S=sorted(S|{ell})
roots={2:81,3:4,5:16,7:8,11:34,13:15,17:4,19:5,41:3,43:2,71:2,73:6,101:4,157:2,167:2,197:2,20789:2,ell:-271}
P,L=map(int,crt([r**32 for r in S],[roots.get(r,9) for r in S]))
assert P%1441440==1238161 and L%1441440==0
assert next(f for f in range(3,40,4) if jacobi_symbol(P,f)==-1)==39
rad=prod(S)
G={}
for a,b in forms:
    g=G[a,b]=gcd(a*P+b,L)
    assert L%(g*rad)==0 and gcd((a*P+b)//g,rad)==1
    assert all(r in S for r in factorint(a))
assert [G[1,i] for i in (0,-1,1,167)]==[1,18480,2,4*1638]
print('pairs, forms, local primes, max content',len(pairs),len(forms),len(S),max(G.values()))
assert G[35,8]==13
print('distinct stripped forms',len({(a*L//G[a,b],(a*P+b)//G[a,b]) for a,b in forms}))
for a,b in sorted(rows):
    g=G[a,b]
    f=max(a,b)
    assert g%4==0 and L%(g*f)==0
    x=(a*P+b)//g%f
    assert all((4*j*pow(x,i,f)+1)%f for j in divisors((g//4)**2) for i in range(3)), (a,b)
print('rows excluded on the two sides combined',len(rows))
U=1638
assert L%(4*U*167)==0
z=(P+167)//(4*U)%167
assert all((4*d*pow(z,i,167)+1)%167 for d in divisors(U*U) for i in range(3))
print('f=167 miss, residual mod 167',z)
def failed(a,b):
    g=G[a,b]
    m=4*a*b
    assert L%(g*m)==0
    z=(a*P+b)//g%m
    return all((P+d*y)%m for d in divisors(g) for y in [1,z])
assert all(failed(a,b) for a,b in pairs)
print('all fixed products excluded under simultaneous primality')

# Positive control on every input of this progression, without Dickson.
f,Q=271,1922043
assert f*Q==52*ell+1 and P%ell==ell-f and (P+f)%(52*ell)==0
assert L%(52*ell)==0 and f%52==11 and Q%52==19
assert step(P,(f+52,Q+52),13,1)==(f,Q)
check(P,f,Q)
print('same progression fixed legal exit f,Q,H',f,Q,13*ell)
