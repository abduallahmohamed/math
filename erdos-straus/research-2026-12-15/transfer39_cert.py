"""Exact transfer obstructions. The search filters are not used for verification."""
from first_three import case,ff,divs,signed,cert
from monotone_seed import check
from fractions import Fraction
from math import prod
P=2783747959441
R=42992302510081

def endpoint(p,t):
    return [(j,f) for j,L in enumerate([p+t,p*t+1,4*t+1,p*p+4*t])
            for f in divs(L) if (p+f)%(4*t)==0]

def replay(p):
    assert not case(p)[1]
    a=p%1560
    assert a in (241,1081)
    small=[]
    for q in range(3,40,4):
        for s,L in [('N',(p+q)//4),('M',(p*q+1)//4)]:
            assert all((4*h+1)%q for h in divs(L*L))
            assert -(p if s=='N' else 1)%q not in signed(ff(L),q)
        small.extend((q,f) for f in divs((p*q+1)//4) if (f+p)%(4*q)==0)
    print('through 39 both ordinary tests miss, transfers',small)
    assert small==([(11,4303)] if p==P else [])
    A=(p+39)//40
    V=(11*p+1 if a==241 else p+11)//156
    W=(p+19 if a==241 else 19*p+1)//260
    rem=set()
    for name,D in zip('AVW',[A,V,W]):
        print(name,D,ff(D))
        rem.update(divs(D))
    rem.remove(1)
    for t in sorted(rem):
        assert not endpoint(p,t)
    print('all four endpoint tests fail',sorted(rem))
    if p==R:
        assert len(rem)==7 and all(t%4==1 for t in rem)
        assert (3,323) in endpoint(p,13)
        H=((p+323)//4)**2//13
        print('shared factor',check(p,323,(4*H+1)//323))
        f,Q=1164713759,791
        T=check(p,f,Q)
        H=(f*Q-1)//4
        assert Q==19+4*193 and all(x%193==0 for x in T) and H%193==0 and H%193**2
        print('small factor at 19',H,T)
    else:
        assert (0,539) in endpoint(p,13)
        print('shared factor',check(p,539,((p+539)//13+1)//539))

def criterion(p,d,r):
    cert(r)
    assert (p*d+1)%(4*r)==0
    w=(p*d+1)//(4*r)
    z=-w%d
    bound=max(2*w*w,2*d*w,Fraction((d*d+1)*w*w,d*z))
    assert r>bound
    sol=[f for f in divs(w) if (p+f)%(4*d)==0]
    assert sol==([4303] if p==P else [])
    for f in sol:
        Q=d+4*r*(w//f)
        D=check(p,f,Q)
        assert [v%r==0 for v in D]==[False,True,True]
    print('d,r,w,z,threshold,retaining f',d,r,w,z,bound,sol)

if __name__=='__main__':
    for p in (P,R):replay(p)
    criterion(P,11,593020907)
    criterion(R,19,16278472453)
    # Test the residue maps on both sides of each complement.
    for a in (1,3,9,13):
        B={a,3*pow(a,-1,19)%19}
        assert {-b*e%19 for b in B for e in [1,5,13,65]} & {i*i%19 for i in range(1,19)}=={4,6,11,16}
    assert {i*j%11 for i in [1,3,13,39] for j in [1,6]}=={1,2,3,6,7}
