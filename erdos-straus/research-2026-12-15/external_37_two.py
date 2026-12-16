"""Exact squarefree-factor search for H supported by 37,41 and p-1."""
from math import isqrt,gcd,lcm
from closure_check import cert
from monotone_seed import info,check,step

def tuples(L):
    # Two complementary ranges. D is uniquely determined by a,b.
    B=(L+1)//3
    threshold=1
    while (threshold+1)**3<=L:threshold+=1
    for D in range(1,min(B,threshold)+1):
        for a in range(1,isqrt(B//D)+1):
            for b in range(max(a,L//(4*D*a)+1),(L+a)//(4*D*a-1)+1):
                yield D,a,b
    for a in range(1,isqrt(B//(threshold+1))+1):
        for b in range(a,B//((threshold+1)*a)+1):
            D=L//(4*a*b)+1
            if D>threshold and 4*D*a*b-L<=a+b:
                yield D,a,b

def brute(L):
    for D in range(1,(L+1)//3+1):
        for a in range(1,isqrt((L+1)//(3*D))+1):
            for b in range(max(a,L//(4*D*a)+1),(L+a)//(4*D*a-1)+1):
                yield D,a,b

def scan(i,j):
    L=37**i*41**j
    counts=[0,0,0]
    out=[]
    for D,a,b in tuples(L):
        T=4*D*a*b-L
        v,r=divmod(a+b,T)
        if r or gcd(D*v,37*41)!=1:continue
        if any(D%(w*w)==0 for w in range(2,isqrt(D)+1)):continue
        assert 4*D*a*b-L>0 and D*a*b<=(L+1)//3 and v*T==a+b
        for x in {a,b}:
            f=4*D*v*x-1
            Q=4*D*v*(a*b//x)-1
            assert f*Q==4*L*D*v*v+1
            counts[0]+=1
            if i and (-f)%37!=2:continue
            counts[1]+=1
            if j and (-f)%41!=17:continue
            counts[2]+=1
            out.append((f,Q,D,v,(-f)%37**((i+1)//2),(-f)%41**((j+1)//2)))
    print('i,j,all,37 filter,41 filter',i,j,*counts,flush=True)
    for row in sorted(out): print('f,Q,D,v,required residues',*row)
    return out

if __name__=='__main__':
    for L in [5,13,37,41,37**3,41**3,37**2*41,41**2*37]:
        assert sorted(tuples(L))==sorted(brute(L))
    catalogue={}
    for n in (1,3,5):
        for i in range(n+1):
            j=n-i
            for f,Q,D,v,r,s in scan(i,j):
                assert f*Q-1==4*37**i*41**j*D*v*v
                catalogue[i,j,f,Q]=(D,v,r,s)
    assert len(catalogue)==47
    small=[(i,j,f,Q) for i,j,f,Q in catalogue if max(i,j)<=3]
    assert len(small)==5
    assert [(i,j,f,Q) for i,j,f,Q in catalogue if i*j]==[(3,2,174971,17519)]
    def fits(p,i,j,f,Q):
        D,v,r,s=catalogue[i,j,f,Q]
        return ((p-1)%(4*D*v)==0 and p%37**((i+1)//2)==r and p%41**((j+1)//2)==s)
    for p,f in [(2073206017,6699255),(21396769,25343),(49940641,479),
                (81506377,25787),(498577,174971)]:
        cert(p)
        assert p%24==1 and p%37==2 and p%41==17
        key,=[key for key in small if key[2]==f]
        assert fits(p,*key)
        Q=key[3]
        start=f+148,Q+148
        assert info(p,*start)[3] and step(p,start,37,1)==(f,Q)
        print('p,start,hit,denominators',p,start,(f,Q),check(p,f,Q))
    for (i,j,f,Q),(D,v,r,s) in catalogue.items():
        assert (2-r)%37**((i+1)//2) or (17-s)%41**((j+1)//2)
    p=50402347886822999427361
    assert not any(fits(p,*key) for key in catalogue)
    print('excluded on exact lifts 2 and 17 through third powers, and at',p)
