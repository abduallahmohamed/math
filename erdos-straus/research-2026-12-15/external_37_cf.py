"""Convergents of the larger root and their periodic congruence tests."""
from math import isqrt,prod
from collections import Counter
from external_37_conic import scan,masks,passes,PER

def cycle(T,A,U,mod):
    D=T*T-8
    R=isqrt(D)
    P,Q=T,2*A
    assert A in (1,2) and R*R<D
    i=0
    hits=[]
    a,b,c,d=1,0,0,1
    first=None
    while True:
        if i==1:
            first=(P,Q)
            # B1 = [[a,1],[1,0]]
            a0=a
        elif i>1 and i%2==1 and (P,Q)==first:
            # B_end * B1^(-1) advances every column by one period
            M=(b,(a-a0*b)%mod,d,(c-a0*d)%mod)
            assert (M[0]*M[3]-M[1]*M[2])%mod==1
            return i-1,M,hits
        k=(P+R)//Q
        a,b,c,d=(a*k+b)%mod,a,(c*k+d)%mod,c
        P=k*Q-P
        assert (D-P*P)%Q==0
        Q=(D-P*P)//Q
        assert Q>0 and Q%2==0 and (A*a*a-T*a*c+(2//A)*c*c-(-1)**(i+1)*(Q//2))%mod==0
        if Q==2*U and i%2==0:
            assert i>0
            hits.append((i,a,c))
        i+=1

def orbit(M,u,v,q,A,n,j,base=37):
    a,b,c,d=(x%q for x in M)
    x=u=u%q
    y=v=v%q
    target=n*pow(base,j,q)%q
    t=0
    hits=[]
    while True:
        if (A*x+(3-A)*y)%q==target:hits.append(t)
        x,y=(a*x+b*y)%q,(c*x+d*y)%q
        t+=1
        if (x,y)==(u,v):return t,hits
        assert t<=q*q

def check(J,c,m,n,j,qs,stats):
    assert J==c*m*n and 4*J-3>3*m*n+3
    mod=prod(qs)
    for A in [1,2]:
        period,M,hits=cycle(4*J-3,A,m*n,mod)
        for i,u,v in hits:
            stats["columns"]+=1
            for q in qs:
                assert q==37 or pow(37,PER,q)==1
                t,ok=orbit(M,u,v,q,A,n,j)
                if not ok:
                    stats[q]+=1
                    break
            else:
                raise AssertionError((J,c,m,n,j,A,i))
if __name__=='__main__':
    tests=list(masks(37))
    qs=[37]+[q for q,_ in tests if pow(37,PER,q)==1 and q<=1009]
    # Known tuple at base 13 must survive both tests and appear at index 2.
    assert passes(2,2,1,list(masks(13)))[1]&1
    _,M,rows=cycle(5,1,1,prod(qs))
    assert (2,9,2) in rows
    for q in qs:
        assert 0 in orbit(M,9,2,q,1,1,1,base=13)[1]
    stats=Counter()
    pending=scan(4096)
    assert len(pending)==22
    for J,c,m,n,size in pending:
        S=passes(J,c,m,tests)[1]
        assert S.bit_count()==size
        for i in range(PER//2):
            if S>>i&1:
                stats['classes']+=1
                check(J,c,m,n,2*i+1,qs,stats)
    print('exponent classes',stats['classes'],'convergent columns',stats['columns'])
    print('excluded by prime',sorted((q,count) for q,count in stats.items() if isinstance(q,int)))
    assert stats['classes']==23 and stats['columns']==sum(count for q,count in stats.items() if isinstance(q,int))
    assert 4096**8*199**7>37**19*100**7
    assert 37**63>9*(37**31)**2
    print('unsplit cutoff',37**31)
