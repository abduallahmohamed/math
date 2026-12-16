"""Five admissible forms, an obstruction conditional on Dickson only."""
from least43profile import *
from itertools import combinations
L=16087**8*14717
K=P//(4*C)
z=2624652912107876119
p=4*C*L*z-f
assert p%P==a and p%47==27 and z%f==1
F=[(z,K),(p,P*L)]
for b,c,d in [(1,215,6888),(1,167,1032),(103,1,344)]:
    assert (b*p+c)%d==b*P*L%d==0
    F.append(((b*p+c)//d,b*P*L//d))
for x,y in F:assert gcd(x,y)==1
for (x,y),(u,w) in combinations(F,2):assert x*w!=u*y
for q in [2,3,5,47,167]:
    assert all(x%q for x,_ in F)
for m,t,(x,y) in zip([215,167,103],[1722,258,86],F[2:]):
    assert 47*167*y%m==0
    assert not any((4*h*pow(x,i,m)+1)%m==0 for h in divisors(t*t) for i in range(3))
    print('grouped miss',m,t,x%m)
print('admissible also after restricting parameter to multiples of 47*167')
