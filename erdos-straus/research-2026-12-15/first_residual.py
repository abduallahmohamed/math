"""Compare three different ways of counting residual prime bases at first d."""
from math import gcd
from sympy import divisors, factorint, isprime
from mutual_cube import neg
from transposed_dual import dual_tests
from omission import enumerate_hit

def hit(p,d):
    S,N=(d+1)//4,(d+p)//4
    H=gcd(S,N)
    for f,W,T in [(1,S,N),(2,N,S)]:
        matched=[]
        for z in divisors(W*W):
            if (z+T)%d:continue
            u,v=z//gcd(z,W),W//gcd(z,W)
            assert W%(u*v)==0 and (z*v-u*W)==0
            costs=tuple(len(factorint(x//gcd(x,h))) for x,h in
                        [(u*v,H),(z,H*H),(W*W//z,H*H)])
            matched.append((f,W,H,z,(u,v),costs))
        direct={(u,v) for u in divisors(W) for v in divisors(W//u)
                if gcd(u,v)==1 and (u*W+v*T)%d==0}
        assert direct=={m[4] for m in matched}
        assert len(direct)==len(list(dual_tests(p,d,f)))
        yield from matched

if __name__=='__main__':
    for p,d in [(53089,19),(1469013121,43),(2689,15),(67369,19)]:
        assert isprime(p) and p%24==1
        assert all(not list(hit(p,k)) for k in range(3,d,4))
        hits=list(hit(p,d))
        assert hits
        print(p,'first d',d,'negative',neg(p,d),'rows',hits)
        if p==53089:assert len(hits)==1 and hits[0][5][0]==2
        if p==1469013121:assert len(hits)==1 and hits[0][5]==(2,2,2)
        if p==2689:
            v=next(j for j in range(2,p) if neg(p,j))
            assert not neg(p,d) and hits[0][1]//hits[0][2]==v**2==169
        if p==67369:
            assert all(not enumerate_hit(p,k,f) for k in range(3,d+1,4) for f in (2,6))
