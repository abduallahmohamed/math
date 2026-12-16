"""Two-block and full-product tests, sharp realizations and legal early exits."""
from math import gcd,prod
from itertools import combinations_with_replacement
from shared13 import cert
from least43gap import info,check,step

def unit(s,i):
    return s*pow(2,i,135)%135
units={unit(s,i):(s,i) for s in (1,-1) for i in range(-17,19)}
assert len(units)==72 and all(gcd(x,135)==1 for x in units)
def support(q,word):
    S={1}
    for x in word:
        S={a*pow(x,i,q)%q for i in range(3) for a in S}
    return S
def miss(q,word):
    S=support(q,word)
    assert (-pow(4,-1,q))%q not in S
    return len(S)
seed=[2]*4+[71]
bad={x for x in units if any((4*x*y+1)%135==0 for y in support(135,seed))}
assert bad=={unit(1,i) for i in range(-16,-7)}|{unit(-1,i) for k in (-10,14) for i in range(k,k+9)}
for w,h,r,q,Q,b in [(4,8,79777,3,263,197),(7,4,4733437,7,51,89)]:
    u=unit(-1,h)
    ok={x for x in units if not bad & support(135,[x,u*pow(x,-1,135)%135])}
    ends={8:[(-1,5),(3,9)],4:[(-3,5),(-1,7)]}[h]
    assert ok=={unit(s,i) for s,(lo,hi) in zip((1,-1),ends) for i in range(lo,hi+1)}
    print('w',w,'allowed intervals',ends)
    counts=[]
    # One -1 suffices for odd count, two for positive even count.
    for nneg in (0,1,2):
        F=[]
        for z in combinations_with_replacement(sorted(ok-{1,134}),6):
            word=z+(134,)*nneg
            if prod(word)%135!=u:continue
            if not bad & support(135,word):F.append(z)
        counts.append(len(F))
        if F:print('six',F)
    assert counts==([2,0,0] if w==4 else [8,0,0])
    U=137**5*r
    V=(71*U-1)//6
    p=4544*U-135
    X=568*V-105
    assert U%135==u and p==384*V-71
    assert (p%256,p%71,p%27,p%5)==(57,7,w,1)
    assert X%11==0 and X*48==71*p+1 and pow(11,35,71)==70
    for a in [137,r,p,V,11,X//11,b]:cert(a)
    sizes=(miss(71,[2]*5+[3,V]),miss(71,[2,2,3,11,X//11]),miss(135,seed+[137]*5+[r]))
    assert 137%135==2 and r%135==unit(-1,h-5)
    start=(q+4*b,Q+4*b)
    assert info(p,*start)[3]>0 and step(p,start,b,1)==(q,Q)
    check(p,q,Q)
    assert (q*Q-1)//4==b
    print('prime',p,'sizes',sizes,'legal',start,'to',(q,Q))
# Positive controls for repeated -1 and the factor cutoff.
for k in [1,3,5]:
    miss(135,seed+[134]*k+[2]*4)
    assert bad & support(135,[134]*k+[2]*8)
for h in (4,8):
    assert bad & support(135,[2]*6+[unit(-1,h-6)])
