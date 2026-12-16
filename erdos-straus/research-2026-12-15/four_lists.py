"""Local verification, with no assumption that simultaneous primes exist."""
from math import gcd
from sympy import primerange, isprime
from sympy.ntheory.modular import crt
from common_prime import signed,ff,divs
from monotone_seed import check,step,info

S=list(primerange(2,64))+[167]
P,L=map(int,crt([r**12 for r in S],[{2:17,3:4,13:2}.get(r,1) for r in S]))
assert P%1441440==1238161 and P%167==P%43==1
assert gcd(P,L)==1
residual={}
for d in range(3,64,4):
    row=[]
    for m,W in enumerate(((P+d)//4,(P*d+1)//4)):
        G=gcd(W,L//4)
        r=W//G
        assert gcd(r,L)==1 and L%(16*d*G)==0
        assert all((L//(4*G))%v==0 for v in S)
        assert -(1 if m else P)%d not in signed(ff(G)+[r],d)
        assert all((4*h*r**i+1)%d for h in divs(G*G) for i in (0,1,2))
        residual[d,m]=r
        if m:
            assert all((P+e*z)%(4*d) for e in divs(G) for z in (1,r))
        else:
            middle=[t for t in divs(G*G) if (W+t)**2%d==0]
            assert middle==([26] if d==63 else [])
            for t in middle:
                assert (L//4)%(d+4*t)==0 and G*G%t==0
                # G²R/t shifts by (G²/t)·L/(4G).
                assert (L//(4*G))%(d+4*t)==0
                assert (G*G//t*r+2*G)%(d+4*t)==136
        row.append(G)
    print('d, N content, M content',d,*row)
assert [residual[t] for t in ((39,0),(11,0),(19,1),(63,0))]==[(P+39)//40,(P+11)//156,(19*P+1)//260,(P+63)//208]
assert len(residual)==32
assert next(r for r in primerange(2,100) if r not in S)==67
print('33 unit forms, first other prime 67')
for p in (P, P+L):
    N=(p+559)//4
    H=35*N//8
    Q=(4*H+1)//559
    assert N%280==0 and 559*Q==4*H+1 and gcd(N,H)==N//8
    assert step(p,(579,Q+20),5,1)==(559,Q)
    check(p,559,Q)
print('559 formula checked on two representatives, primality not assumed')
base=1238161
for j in (1,3,5,7):
    p=base+1441440*j
    assert not isprime(p)
assert (base+39)//40>4573 and (base+1441440*9+63)//208>55866
print('small whole Z candidates composite')
