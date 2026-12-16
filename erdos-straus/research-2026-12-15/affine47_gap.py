"""Can c=1,3 for a=2 close the 289 branch after the two affine transfers?"""
from mordell_289 import residues,S,L,R,ok,negative,ff,isprime,cert,div,W,check
def missed(p):
    return all(not any((d+p)%(8*c)==0 for d in div(2*p+c)) for c in (1,3))
def search(all_c=False):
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
            if all_c:
                from affine47_split import solve,verify
                ans=next(solve(p),None)
                if ans is not None:
                    verify(p,ans)
                    continue
            for q in (3,7,11,15,23,31,47):
                for side in ('N','M'):
                    if q==47 and side=='M':continue
                    assert all((4*h+1)%q for h in div(W(p,q,side)**2))
            print('joint miss',p,'A',ff((p+23)//24),'two products',ff(2*p+1),ff(2*p+3))
            f,Q=next((q,(4*h+1)//q) if side=='N' else ((4*h+1)//q,q)
                     for q in range(3,300,4) for side in 'NM'
                     for h in div(W(p,q,side)**2) if (4*h+1)%q==0)
            print('other',f,Q,check(p,f,Q))
            return
    print('bounded miss search only',80*mod)
if __name__=='__main__':
    search()
    print('unbounded c at a=2')
    search(True)
