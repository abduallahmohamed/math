"""Fixed-s stopping check, both orientations permitted."""
from math import gcd
from sympy import divisors, factorint
from promotion import lucas
from monotone_seed import check

def rows(p,s):
    for d in divisors(24):
        for side,n in [('H',4*s*d*d+1),('Y',p*p+4*s*d*d)]:
            for r in factorint(n):
                lucas(int(r))
            for f in divisors(n):
                t,rem=divmod(p+f,4*s*d)
                if rem:continue
                a,b=(d,t) if side=='H' else (t,d)
                H=s*a*a
                assert (4*H+1)%f==0
                Q=(4*H+1)//f
                check(p,f,Q)
                g=gcd(a,b)
                product=a*b//(g*g)
                cost=sum(factorint(product//gcd(product,p-1)).values())
                yield side,d,f,Q,t,cost

p=28730531314489
lucas(p)
assert next(i for i in range(2,38) if pow(i,p//2,p)==p-1)==37
assert not list(rows(p,37))
print('s=37, H and Y rows with d dividing 24 all empty')
for s in range(38,501):
    if pow(s,p//2,p)!=p-1:continue
    win=next((row for row in rows(p,s) if row[-1]<=1),None)
    if win:
        print('first s giving cost at most one on these rows',s,win)
        break
else:print('no cost at most one through 500 on these rows')
from monotone_seed import step, info
side,d,f,Q,t,cost=win
assert (s,side,d,cost)==(86,'Y',1,1)
lucas(t)
assert step(p,(f+8,Q+8),2,1)==(f,Q)
assert info(p,f+8,Q+8)[3]>0
print('legal predecessor and terminal',(f+8,Q+8),(f,Q))
