from sympy import isprime, divisors, factorint
from monotone_seed import check,step
p=28730531314489
assert p%24==1 and isprime(p) and isprime((p-1)//24)
assert p%37==20 and next(i for i in range(2,38) if pow(i,p//2,p)==p-1)==37
S={2,3,5,37}
for f in [19,111]:
    n=(p+f)//4
    print(f,n,sorted(factorint(n).items()))
    hits=[]
    for H in divisors(n*n):
        if (4*H+1)%f:continue
        Q=(4*H+1)//f
        check(p,f,Q)
        fac=factorint(H)
        r=min(fac)
        assert step(p,(f+4*r,Q+4*r),r,1)==(f,Q)
        M=(p*Q+1)//4
        swap=M*M//H
        check(p,4*n*M//H-p,Q)
        counts=[len(set(factorint(v))-S) for v in (H,swap)]
        print(H,Q,sorted(fac.items()),counts)
        hits.append(counts)
    assert hits and min(h[0] for h in hits)==(2 if f==19 else 1)
