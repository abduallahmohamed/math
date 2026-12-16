"""Test whether mixed catalogue misses also permit all forced-prime conditions."""
from mordell_sign import *
from itertools import product
from families import _crt
R=json.loads(Path('mordell_residual.json').read_text())['289']
U={q:tables(840*23*q) for q in (11,13,17,19)}
S=[z for z in rows(289) if z[1]!=15]
def ok(p,r):
    if any(W(p,q,s)%r==0 and pow(r,q//2,q)==q-1 for s,q,g in S):return False
    if (p+23)%r==0 and r%23 not in (1,p%23):return False
    return True
def residues():
    for v in (5,14):
        B=[_crt(p,L,v,23) for p in R['baseMiss']]
        B=[p for p in B if not any(lookup(p,T) for T in U.values())]
        A=[p for p in B if all(ok(p,r) for r in (5,7,11,13,17,19,23))]
        print(v,'before and after signs',len(B),len(A),flush=True)
        for p in A:
            for w in (1,7):
                x=next(t for t in range(p,6*L*23,L*23) if t%16==1 and t%9==w)
                yield x
def test():
    B=sorted(residues())
    print('compatible before 31,47',len(B))
    if not B:return
    mod=6*L*23
    # p=1 mod16 in this branch. Hence 20|N31 and its signed ratios cover all squares.
    assert {h*pow(20,-1,31)%31 for h in div(400)}=={x*x%31 for x in range(1,31)}
    first=True
    for i in range(80):
        for x in B:
            p=x+mod*i
            if not all(p%r in R['extraMiss'][str(r)] and ok(p,r) for r in (31,47)):continue
            if not isprime(p):continue
            if any(any(pow(z,q//2,q)==q-1 for z in ff(W(p,q,s))) for s,q,g in S):continue
            if [z%23 for z in ff((p+23)//24) if z%23!=1]!=[p%23]:continue
            cert(p)
            if first:
                assert p==1007563489
                r=(p+23)//24
                cert(r)
                assert r>23*(23**2+1)*36
                assert {h%23 for h in div(36)}.isdisjoint({8,16})
                assert info(p,51,491)[3]==2165
                assert step(p,(51,491),5,1)==(31,471)
                print('first',p,r,check(p,31,471))
                first=False
            assert (p+31)%80==0
            if any(pow(z,15,31)!=1 for z in ff((p+31)//4)):continue
            if any((4*h+1)%23==0 for h in div(((p*23+1)//4)**2)):continue
            print('strengthened survivor',p,ff((p+23)//24),[(s,q,ff(W(p,q,s))) for s,q,g in S+[('N',31,20),('M',23,6)]])
            f,Q=next((q,(4*h+1)//q) if side=='N' else ((4*h+1)//q,q)
                 for q in range(3,300,4) for side in 'NM'
                 for h in div(W(p,q,side)**2) if (4*h+1)%q==0)
            assert (f,Q)==(15,3203)
            assert actual(p,'N',15,2)==(15,3203)
            print('alternative',f,Q,check(p,f,Q))
            assert not any((4*h+1)%23==0 for h in div(((p+23)//4)**2))
            return
    print('bounded search only',80*mod)
if __name__=='__main__':test()

def joint15():
    B=sorted(residues())
    mod=6*L*23
    U15=S+[('N',31,20),('N',15,2),('M',15,2)]
    for i in range(80):
        for x in B:
            p=x+mod*i
            if not all(p%r in R['extraMiss'][str(r)] and ok(p,r) for r in (31,47)):continue
            if not isprime(p):continue
            if any(any(negative(z,q) for z in ff(W(p,q,s))) for s,q,g in U15):continue
            if [z%23 for z in ff((p+23)//24) if z%23!=1]!=[p%23]:continue
            if any((4*h+1)%23==0 for h in div(((p*23+1)//4)**2)):continue
            cert(p)
            for q in (3,7,11,15,23,31):
                for side in ('N','M'):
                    w=W(p,q,side)
                    assert all((4*h+1)%q for h in div(w*w))
            assert 15*W(p,23,'N')-W(p,15,'M')==86
            assert gcd(W(p,23,'N'),W(p,15,'M'))==2
            f,Q=next((q,(4*h+1)//q) if side=='N' else ((4*h+1)//q,q)
                     for q in range(3,300,4) for side in 'NM'
                     for h in div(W(p,q,side)**2) if (4*h+1)%q==0)
            print('joint15',p,ff((p+23)//24),ff((15*p+1)//4),f,Q,check(p,f,Q))
            return
    print('no witness in bounded range only',80*mod)
if __name__=='__main__':
    cert(12011)
    assert info(22547817889,48059,51247)[3]==168045901
    assert step(22547817889,(48059,51247),12011,1)==(15,3203)
    joint15()
