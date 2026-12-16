"""Exact stopping test and variable-label rescue. No reliance on search completeness."""
from first_three import case,ff,divs,signed,cert
from monotone_seed import check
p=2783747959441
d=39
r=69593698987
u=10
cert(r)
assert p==4*u*r-d and p%1560==241 and not case(p)[1]
found=[]
for q in range(3,40,4):
    for side,A in [('N',(p+q)//4),('M',(p*q+1)//4)]:
        F=ff(A)
        D=divs(A*A)
        assert all((4*h+1)%q for h in D)
        assert (-(p if side=='N' else 1))%q not in signed(F,q)
        print(q,side,F,len(D),'miss')
    for f in divs((p*q+1)//4):
        if (p+f)%(4*q)==0:
            Q=q+(p*q+1)//f
            found.append((q,f,Q))
            print('transfer',q,f,Q,check(p,f,Q))
assert found==[(11,4303,7116250895)]
assert r>d*(d*d+1)*u*u
assert all((u*r+t)**2%d for t in divs(u*u))
assert d-1 not in signed(ff(r*u),d)
print('excluded prime',r,'threshold',d*(d*d+1)*u*u)
print('positive control at 43',check(p,43,(4*364027+1)//43))
# The exceptional t case can actually occur even with a missed base.
p,d,u,r,t=210193,19,1,52553,1
cert(p);cert(r)
assert p==4*u*r-d and p%24==1 and r>d*(d*d+1)*u*u
assert all((4*h+1)%d for h in divs((u*r)**2))
f=d+4*t
assert (u*r+t)**2%d==0 and (u*u*r//t+2*u)%f==0
Q=(4*r*((u*u*r//t+2*u)//f)+1)//d
assert (p*Q+1)%(4*r)==0
print('positive retention case',p,d,f,Q,check(p,f,Q))
