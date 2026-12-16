"""Exact ordinary 71 obstructions with 30 dividing the shifted number."""
from collections import Counter
from math import gcd
from sympy import divisors
from shared13 import ff,cert
from least43gap import check
from m71_uniform import scan
q=71
log={pow(-2,i,q):i for i in range(70)}
assert len(log)==70 and log[53]==33 and 4*53%q==70
base={log[h%q] for h in divisors(900)}
assert len(base)==25
alphabet=list(range(1,70,2))+list(range(2,70,2))
def walk(prefix,A,lo):
    if prefix:
        yield prefix,A
    for i in range(lo,len(alphabet) if prefix else 35):
        j=alphabet[i]
        B={(x+t*j)%70 for x in A for t in (0,1,2)}
        if 33 in B:continue
        assert len(B)>len(A)
        yield from walk(prefix+(j,),B,i)
def word(X):
    return tuple(sorted((log[r%q] for r in ff(X) if r%q!=1),key=alphabet.index))
def miss(w):
    return all(j%2==0 for j in w) or w in atlas
atlas=dict(walk((),base,0))
def report():
    counts=Counter(map(len,atlas))
    assert counts=={1:10,2:29,3:5,4:1}
    print('miss with negative by length',sorted(counts.items()))
    for w,A in sorted(atlas.items()):
        print(w,'occupied',len(A),'4W mod71',120*pow(-2,sum(w),q)%q)
    Y={w for w in atlas if sum(w)%70==log[pow(120,-1,q)]}
    assert Y=={(21,37),(21,21,16)}
    assert all(len(atlas[w])==69 for w in Y)
    assert all(w.count(16)<=1 and 28 not in w for w in atlas)
    X3={w:120*pow(-2,sum(w),q)%q for w in atlas if 16 in w}
    assert X3=={(21,16):17,(63,16):46,(21,21,16):1}
    print('Y',sorted(Y),'X with 3',sorted(X3.items()))
    for p in (67472783569,152921187169,172187338129):
        cert(p)
        assert p%840==289 and p%16==1
        X,Y=(p+71)//120,(71*p+1)//120
        assert Y==71*X-42
        for side,Z in [('N',X),('M',Y)]:
            w=word(Z)
            H=next((h for h in divisors((30*Z)**2) if (4*h+1)%71==0),None)
            assert miss(w)==(H is None)
            if H:
                k=(4*H+1)//71
                check(p,*((71,k) if side=='N' else (k,71)))
            print(p,side,w,'first H',H)
    L=24690960
    for a in (15326929,3518209,8023969,20906209):
        assert gcd(a,L)==1 and (a%840,a%16,a%27)==(289,1,1)
        assert a%71 in (17,46) and a%23 in (5,14)
        result=scan(a,L)
        assert not any(result)
        print('templates',a,a%71,a%23,tuple(map(len,result)))
    # At p=17 mod71, N551 = 14910 Z. Test the intact Z and every one-cut split.
    f,B=551,14910
    assert all(gcd((a+f)//4,L//4)==B for a in (15326929,3518209))
    units=[i for i in range(1,f) if gcd(i,f)==1]
    forbidden={-pow(4*h,-1,f)%f for h in divisors(B*B)}
    rows=[r for r in units if pow(4*B*r,9,19)==1]
    left=[r for r in rows if r not in forbidden and r*r%f not in forbidden]
    assert (len(rows),len(left))==(252,95)
    print('N551 rows, left',len(rows),len(left))
    def allowed(r):
        return [x for x in units if all(pow(x,i,f)*pow(r*pow(x,-1,f),j,f)%f
                   not in forbidden for i in range(3) for j in range(3))]
    n,r,A=min((len(A),r,A) for r in left for A in (allowed(r),))
    assert (n,r)==(10,485)
    print('smallest allowed divisor set',r,4*B*r%19,4*B*r%29,A)
    # Full subgroup obstruction. If a factor extends support by zero,
    # that support contains its subgroup, including the order-seven part.
    assert len(units)==504 and pow(20,7,f)==1 and 20%19==1
    assert {i for i in units if pow(i,7,f)==1}=={pow(20,i,f) for i in range(7)}
    for b in (14910,2130):
        forbidden={-pow(4*h,-1,f)%f for h in divisors(b*b)}
        if b==2130:
            assert all(gcd((a*f+1)//4,L//4)==b for a in (8023969,20906209))
            left=[pow(4*b,-1,f)]
        assert all(r not in forbidden and r*r%f not in forbidden for r in left)
        assert all(any(pow(20,i,f)*pow(r,j,f)%f in forbidden
                       for i in range(7) for j in range(3)) for r in left)
        print('order-seven obstruction',b,len(left),'max divisor alphabet',max(len(allowed(r)) for r in left))
        r,x,y=(2,7,185) if b==14910 else (430,45,141)
        assert r in left and pow(x,4,f//19)!=1 and pow(x,5,f)*y%f==r
        assert all(pow(x,i,f)*pow(y,j,f)%f not in forbidden for i in range(11) for j in range(3))
        print('five-term separation',b,r,x,y)
if __name__=='__main__':report()
