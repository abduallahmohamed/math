"""Local obstruction to using only the least positive Q for each g|V at f=167.
All simultaneous prime values are conditional on Dickson. No search for them."""
from math import gcd
from sympy import divisors,factorint,primerange
from sympy.ntheory.modular import crt

d=167
u=13*1638
Qset=sorted({(52*g*(-pow(52*g,-1,d)%d)+1)//d for g in divisors(u//13)})
assert len(Qset)==16
# Keep the preceding 32 labels on the narrower progression as well.
labels=list(range(3,64,4))
forms={(1,0),(1,d)}|{(1,q) for q in labels}|{(q,1) for q in labels+Qset}
S=set(primerange(2,68))|{167}
for a,b in forms:
    S.update(factorint(a+b))
    S.update(factorint(a))
    if b:S.update(factorint(b))
S=sorted(S)
assert len(forms)<min(r for r in primerange(2,1000) if r not in S)
P,L=map(int,crt([r**20 for r in S],[{2:17,3:4,13:2}.get(r,1) for r in S]))
assert P%1441440==1238161 and P%167==1
for a,b in forms:
    c=gcd(a*P+b,L)
    assert gcd((a*P+b)//c,L)==1
    assert all(L//c%r==0 for r in S)
    if (a,b)==(1,d):assert c==4*u
# Earlier ordinary N and M misses through 63, assuming prime residuals.
for q in labels:
    for a,b in ((1,q),(q,1)):
        w=(a*P+b)//4
        G=gcd(w,L//4)
        assert L%(4*G*q)==0
        assert all((4*h*pow(w//G,i,q)+1)%q for h in divisors(G*G) for i in range(3))
# Full direct miss and no large-prime retention.
s=(P+d)//(4*u)
assert L%(4*u*d)==0
assert all((4*b*pow(s,i,d)+1)%d for b in divisors(u*u) for i in range(3))
assert all((u*s+t)%d for t in divisors(u*u))
print('forms, S size, V/Sprime, Sprime mod167',len(forms),len(S),u//13,s%d)
for Q in Qset:
    assert Q%52==19
    w=(P*Q+1)//52
    G=gcd(w,L//52)
    assert L%(52*G*Q)==0
    assert all((52*b*pow(w//G,i,Q)+1)%Q for b in divisors(13*G*G) for i in range(3))
    print('Q, G, residual mod Q',Q,G,w//G%Q)
