"""Direct controller theorem, p=121 mod 840, nonsquare mod 13. No prime search."""
from math import gcd,lcm
from collections import Counter
from least43gap import check,info,step
from sympy import divisors
period=lcm(840,13,16,9)
def params(p):
    assert p%840==121
    b=p%13
    if b==2:
        if p%16==9:return 39,20,16,1
        if p%9==1:return 63,52,2,1
        if p%9==4:return 63,52,26,2
        if p%9==7:return 11,117,1053,0
    return {5:(39,5,25,1),6:(7,26,26,0),7:(19,455,2275,0),
            8:(39,5,1,1),11:(15,26,26,0)}.get(b)
def rule(p):
    f,n,h,i=params(p)
    t,u=divmod(p+f,4*n)
    assert u==0 and n*n%h==0
    Q,s=divmod(4*h*t**i+1,f)
    assert s==0 and Q%4==3
    # Each h has a known common prime with n.
    r=next((r for r in (2,5,7,13) if n%r==h%r==0),None)
    if r is None:
        assert h==i==1 and t>1
        r=int(divisors(t)[1])
    start=(f+4*r,Q+4*r)
    if info(p,*start)[3]:assert step(p,start,r,1)==(f,Q)
    return f,Q,check(p,f,Q)
if __name__=='__main__':
    tally=Counter()
    for a in range(121,period,840):
        if pow(a,6,13)!=12:
            assert params(a) is None
            continue
        f,n,h,i=params(a)
        assert period%(4*n)==0 and (i==0 or period%(4*n*f)==0)
        for p in (a,a+period):
            assert params(p)==params(a)
            rule(p)
        tally[params(a)]+=1
    print('period',period,'classes',sum(tally.values()),'formulas',sorted(tally.items()))
    assert sum(tally.values())==36 and len(tally)==9
