"""F=39. A necessary branch split and an exact local decision on p=1 mod 5."""
from first_three import *
from math import gcd
for u in (2,3):
    p=next(z for z in range(1,121,24) if z%5==u)
    assert any(W%5==0 for W in ((p+3)//4,(3*p+1)//4))
    assert (4*5+1)%3==0
left=[]
for p in range(1,1561,24):
    if pow(p,6,13)!=12 or p%5 not in (1,4):continue
    known=[]
    for q in (7,11,31,39):
        for side,A in [('N',(p+q)//4),('M',(p*q+1)//4)]:
            L=gcd(A,390)
            # Use only fixed forced factors, except at 39 where p mod 39 is fixed too.
            if any((4*H+1)%q==0 for H in divs(L*L)):known.append((q,side))
            if q==31 and L%130==0:
                # F=39 means p is square mod 31. 130 is guaranteed, 260 need not be.
                T=[1] if side=='M' else sorted({x*x%31 for x in range(1,31)})
                if all(any((4*h*pow(t*pow(520,-1,31),e,31)+1)%31==0
                           for h in divs(130**2) for e in range(3)) for t in T):
                    known.append((q,side))
            if q==39 and side=='N' and -p%q in signed(ff(L),q):known.append((q,side))
    if not known:left.append((p,p%5,p%13))
print('not closed by forced factors (mod 1560,5,13)',left)
assert left==[(241,1,7),(1081,1,2)]
U=[i for i in range(1,39) if gcd(i,39)==1]
for s in (7,28):
    allowed=[r for r in U if -s%39 not in signed([2,5,r,s*pow(r,-1,39)%39],39)]
    assert allowed==[1,s] and s*s%39 not in allowed
    assert -s%39 not in signed([2,5,s],39)
    print('s, allowed divisor residues',s,allowed)
for p in [355609,451609,1290643369,12199750201,79161092641]:
    cert(p)
    assert nu(p)==13 and all(pow(t,p//2,p)==1 for t in range(3,39,4))
    early=[(q,s) for q in range(3,39,4) for s,A in [('N',(p+q)//4),('M',(p*q+1)//4)]
           if any((4*H+1)%q==0 for H in divs(A*A))]
    print('p and earlier exits',p,early)
    if p==12199750201:
        assert early==[(35,'N'),(35,'M')] and p%1560==1081 and case(p)[1]
    elif p==79161092641:
        assert not early and p%1560==241 and case(p)[1]
    else:assert early and not case(p)[1]
# This prime satisfies the original F=39 hypothesis only if 31 is a square,
# which it is not. It catches the erroneous unconditional extra factor 2.
bad=1132088329
cert(bad)
assert bad%1560==next(x for x in range(1,1561,24) if x%5==4 and x%13==8)
assert (bad+31)%520==0 and (bad+31)%1040!=0 and pow(bad,15,31)==30
assert not any((4*h+1)%31==0 for h in divs(((bad+31)//4)**2))
assert [t for t in range(1,31) if not any((4*h*pow(t*pow(520,-1,31),e,31)+1)%31==0
       for h in divs(130**2) for e in range(3))]==[11,24,27]
allowed19={}
for t in sorted({r*r%19 for r in range(1,19)}):
    w=t*pow(260,-1,19)%19
    ok=[r for r in range(1,19) if -t%19 not in signed([5,13,r,w*pow(r,-1,19)%19],19)]
    if ok:allowed19[t]=ok
assert allowed19=={1:[1,3,9,13],17:[1,13]}
print('19 allowed divisor residues per target',allowed19)
for core in ([3],[9,13],[3,3,13]):
    assert 18 not in signed([5,13]+core,19)
assert -17%19 not in signed([5,13,13],19)
