"""Stop each of the two 14 mod 23 tests at the first uncovered 7-adic lift."""
from variable_289 import cover,formula,gcd,bad
from sympy.ntheory.modular import crt
for side in [17,46]:
    a,G=map(int,crt([16,27,5,7,11,13,17,19,23,71,29],[1,1,4,2,4,9,16,1,14,side,1]))
    if side==46:G//=29;a%=G
    assert not cover(G,[a])[0] and formula(a,G) is None and bad(a,G)=='left'
    for j in range(7):
        p=next(a+G*i for i in range(7) if (a+G*i)%49==2+7*j)
        F=cover(G*7,[p])[0] or formula(p,G*7)
        print(side,p,7*G,p%49,F)
        if not F:
            U=(2*p+3)//77
            assert j==2 and gcd(U,7*G)==1 and (U%24,U%7,U%23)==(1,3,1)
            assert (2*G*7//77)%(24*7*23)==0
            break
    else:raise AssertionError
