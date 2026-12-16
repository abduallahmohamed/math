"""First successful common modulus, with and without lifting a label."""
from common_prime import cert, divs
from monotone_seed import check


def rows(p, ceiling):
    for R in range(1,ceiling+1):
        m=4*R
        a,b=(-p)%m, (-pow(p,-1,m))%m
        w=(a*b-1)//m
        assert a*b==1+m*w and w>0
        for t in sorted(divs(R)):
            if t<w:continue
            for i,j in lifts(t-w,a,b):
                f,Q=a+m*i,b+m*j
                if f<p:
                    yield R,a,b,w,t,f,Q


def lifts(n,a,b):
    if n==0:yield 0,0
    else:
        if n%b==0:yield n//b,0
        if n%a==0:yield 0,n//a


if __name__=='__main__':
    p=26053160401
    cert(p)
    assert p%24==1
    hits=list(rows(p,1924))
    first=hits[0]
    direct=next(r for r in hits if r[3]==r[4])
    assert first==(1313,83,1139,18,101,83,6391)
    assert direct==(1924,655,47,4,4,655,47)
    for row in (first,direct):
        R,a,b,w,t,f,Q=row
        assert (f*Q-1)//4==R*t and (p+f)%(4*R)==0
        print('p,R,a,b,w,t,f,Q,denominators',p,*row,check(p,f,Q))
    p=16921
    cert(p)
    for f in (3,7,11):
        N=(p+f)//4
        pairs=sorted((R,t) for R in divs(N) for t in divs(R) if (4*R*t+1)%f==0)
        assert pairs==([] if f<11 else [(4233,51),(4233,249)])
        print('p,f,all R and t',p,f,pairs)
        for R,t in pairs:
            Q=(4*R*t+1)//f
            assert Q>4*R
            check(p,f,Q)
