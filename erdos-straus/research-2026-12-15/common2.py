"""Test the common-label implication on the previously fixed 289 branch."""
from affine47_gap import residues,S,L,R,ok,isprime,negative,ff,W,div,missed,cert
from affine47_split import solve,verify
from math import gcd
def eligible():
    B=sorted(residues())
    U=S+[('N',31,20),('N',15,2),('M',15,2),('N',47,84)]
    mod=6*L*23
    for i in range(80):
        for x in B:
            p=x+mod*i
            if not all(p%r in R['extraMiss'][str(r)] and ok(p,r) for r in (31,47)):continue
            if not isprime(p):continue
            if any(any(negative(z,q) for z in ff(W(p,q,s))) for s,q,g in U):continue
            if [z%23 for z in ff((p+23)//24) if z%23!=1]!=[p%23]:continue
            if any((4*h+1)%23==0 for h in div(((p*23+1)//4)**2)):continue
            if not missed(p):continue
            cert(p)
            for q in (3,7,11,15,23,31,47):
                for side in ('N','M') if q!=47 else ('N',):
                    assert all((4*h+1)%q for h in div(W(p,q,side)**2))
            yield p
def classify(p):
    out=sorted({verify(p,t) for t in solve(p)})
    D,Q={d for d,_ in out},{q for _,q in out}
    for k in D|Q:
        n,m=(p+k)//8,(p*k+1)//8
        assert ((k*k-1)//8)%gcd(n,m)==0
        assert (k in D)==any((16*u+1)%k==0 and n//u%2 for u in div(n))
        assert (k in Q)==any((u+2)%k==0 and u%2 for u in div(m))
    print('p',p,'hits',out,'intersection',sorted(D&Q),flush=True)
    return out,D&Q
if __name__=='__main__':
    for p in eligible():
        out,I=classify(p)
        if out and not I:
            from least43gap import info,step,check
            assert p==152921187169 and len(out)==12
            start=(91,33392571)
            assert info(p,*start)[3:]==(484185265,95)
            dest=step(p,start,5,1)
            assert dest==(71,33392551) and dest in out
            print('strict local replay',start,'to',dest,check(p,*dest))
            break
    else:print('no separation in saved range')
