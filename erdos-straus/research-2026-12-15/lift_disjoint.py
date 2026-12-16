"""One prime falsifying transfers that keep even a single factor of M.
Enumerate normalized R,t and both possible lifts. No search over H divisors here.
"""
from math import gcd
from common_prime import cert
from monotone_seed import check
from exit_modulus import lifts


def rows(p):
    out=set()
    for R in range(1,(p+1)//2):
        m=4*R
        a,b=(-p)%m,(-pow(p,-1,m))%m
        w=(a*b-1)//m
        for h in {a,b}:
            for t in range(w,R+1,h):
                if R%t:continue
                for i,j in lifts(t-w,a,b):
                    f,Q=a+m*i,b+m*j
                    if f>=p: continue
                    N,H=(p+f)//4,R*t
                    if gcd(N,H)!=R:continue
                    assert f*Q==4*H+1 and f%4==Q%4==3
                    check(p,f,Q)
                    out.add((f,Q,R))
    return sorted(out)


def test(p):
    cert(p)
    rows_p=rows(p)
    print('p, exits with f<p, first label not lifted',p,len(rows_p),sum(f<4*R for f,Q,R in rows_p))
    return rows_p


if __name__=='__main__':
    from monotone_seed import targets
    for p in (73,241,3049):
        assert {(f,Q) for f,Q,R in test(p)}=={(f,Q) for f,Q in targets(p) if f<p}
    p=1158361
    F,q=290903,115
    R0=109*277
    M=(p*q+1)//4
    assert M==109*277*1103 and F>4*R0
    got=test(p)
    shared=[(f,Q,R) for f,Q,R in got if gcd(M,(p*Q+1)//4)>1]
    assert shared==[(F,q,R0)]
    assert len(got)==65 and sum(f<4*R for f,Q,R in got)==63
    print('every shared row',shared)
    print('rows lifting f',[(f,Q,R) for f,Q,R in got if f>4*R])
    f,Q,R=next(row for row in got if row[0]<4*row[2])
    print('first opposite control', f,Q,R,check(p,f,Q))
