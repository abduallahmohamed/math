"""Direct divisor criterion and a complete square-root test for A dividing F."""
from math import gcd,isqrt
from anchor25 import ff,divs,witness,check,cert
from variable_bridge import transfer

def labels(p,d):
    F,a=(p-1)//4,(d+1)//4
    N,g=F+a,gcd(F,a)
    assert p%4==1 and 3<=d<p and d%4==3 and gcd(p,d)==1
    S={x%d for x in divs(N)}
    V={a//G%d for G in divs(g)}
    f1=any((-x)%d in S for x in S)
    hits=[]
    for x in divs(N):
        for G in divs(g):
            if (x+a//G)%d:continue
            A=gcd(x,G)
            D=G*x//(A*A)
            C=N//(A*D)
            assert F%A==0 and A*D*C==N
            row,_=witness(p,A,C,d,2)
            hits.append(row)
    assert bool(hits)==any((-v)%d in S for v in V)
    assert f1==any((x+y)%d==0 for x in divs(N) for y in divs(N//x))
    return f1,sorted(set(hits))

def all_rows(p):
    F=(p-1)//4
    out=set()
    for A in divs(F):
        if F<3*A*A-4*A:continue
        H=F//A
        bound=(1+isqrt(1+8*H))//4
        for j in range(1,bound+1):
            d=4*A*j-1
            for D in divs(H+j):
                if (4*A*A*D+1)%d:continue
                C=(H+j)//D
                out.add(witness(p,A,C,d,2)[0])
        for k in range(1,bound+1):
            Q=4*A*k-1
            for D in divs(p*k-H):
                d,s=divmod(4*A*A*D+1,Q)
                if s:continue
                C,t=divmod(p+d,4*A*D)
                assert not t
                out.add(witness(p,A,C,d,2)[0])
    return out

def run():
    p=169807029841
    check(p)
    for d in [23,35,43]:
        f1,hits=labels(p,d)
        assert (f1,bool(hits))=={23:(True,True),35:(True,False),43:(False,True)}[d]
        print('input',p,'d',d,'F1',f1,'restricted F6 rows',hits)
    assert 11*141879*3*9067==(p+35)//4 and (11+141879)%35==0
    p=39769
    cert(p)
    F=(p-1)//4
    rows=all_rows(p)
    src={A*D//gcd(A*D,F) for _,A,B,C,D,Q in rows}
    assert len(rows)==6 and src=={51,65,85,833,905,1810}
    for row in rows:
        _,A,B,C,D,Q=row
        G=gcd(A*D,F)
        assert transfer(p,G,A*D//G)[1]==row
    print('input',p,'rows',len(rows),'all sources',sorted(src))

def control():
    p=82282489
    L=(p-1)//24
    assert 24*L+1==p and L>8
    cert(L);cert(p)
    for A,expected in [(1,8),(2,9),(3,6),(6,5)]:
        H=6*L//A
        for j in range(1,expected+1):
            q=4*A*j-1
            hits=set()
            for side,N in enumerate([H+j,p*j-H]):
                for D in divs(N):
                    other,r=divmod(4*A*A*D+1,q)
                    if r:continue
                    d=other if side else q
                    hits.add(witness(p,A,(p+d)//(4*A*D),d,2)[0])
            assert bool(hits)==(j==expected)
        print('stress',p,'A',A,'min(j,k)',expected,'example',min(hits))
    for p,ok in [(73,False),(97,True)]:
        cert(p)
        N=(p+3)//4
        assert p%24==1 and any(l%3==2 for l in ff(N))==ok
        assert any((4*D+1)%3==0 for D in divs(N))==ok

if __name__=='__main__':
    run()
    control()
