from sympy import divisors,isprime
from math import gcd
from functools import lru_cache
from shared13 import L,base
@lru_cache(None)
def divs(n): return list(map(int,divisors(n)))
def search(u,v,D=143,t=123,q0=479):
    m=4*D
    assert u*t>v and u<q0*v
    upper=D*(v*v*q0+u*u*t)//(q0*t)
    for b in range(1,upper+1):
        if (b*t-D*v*v)%4:continue
        n=v*(u*D*v-b)
        if not n:continue
        for w in divs(abs(n)):
            d,r=divmod(D*v*v+4*w*w,b)
            if r or d%m!=t: continue
            a,r=divmod(u*d-v,4*w)
            if r or not a:continue
            q,r=divmod(m*a*a+1,d)
            if r or q%m!=q0:continue
            yield a,d,q,w,b
def allowed(a,d):
    return [(p,t) for p in base for t in base[p] if (p+d)%gcd(L,572*a)==0 and (a%19 or (t+d)%19==0)]

from shared13 import ff,cert,reach,pairs,triple
from math import lcm
from sympy.ntheory.modular import crt

def direct(u,v):
    # Independent finite search using two positive integers with bounded product.
    r=set()
    limit=(143*u*v-1)//4
    for w in range(1,limit+1):
        for z in range(1,limit//w+1):
            e=143*u*v-4*w*z
            a,t=divmod(u*w+v*z,e)
            if t:continue
            d,t=divmod(4*a*w+v,u)
            if t or d%572!=123:continue
            q,t=divmod(4*a*z+u,v)
            if t or q%572!=479:continue
            assert d*q==572*a*a+1
            r.add((a,d,q))
    return r

def fixed():
    allrows=[]
    for j in range(3,123,4):
        for side,u,v in [('N',1,j),('M',j,1)]:
            vals=direct(u,v)
            assert vals=={(a,d,q) for a,d,q,_,_ in search(u,v)}
            for a,d,q in sorted(vals):
                if allowed(a,d):allrows.append((side,j,a,d,q))
    print('A divides one earlier entry, shift <123',allrows)
    assert allrows==[('N',7,29,123,3911),('N',71,218,56751,479),('M',83,29,123,3911)]

def overlap():
    # x=d for N and x=Q for M. y is the other label.
    survivors=[]
    for h in range(11,24,4):
        for D in range(13,26):
            for z in range(h+1,(1235-h)//(4*D)+1):
                j=h+4*D*z
                y,r=divmod(1+4*D*z*z,h)
                if r:continue
                a,r=divmod(1+j*z,h)
                assert r==0
                x=j+4*D*a
                assert x*y==1+4*D*a*a and min(x,y)>j
                ok=[]
                for name,d in [('N',x),('M',y)]:
                    if any((d+b)%gcd(L,4*D*a)==0 and (D*a%19 or -d%19 in base[b]) for b in base):
                        ok.append(name)
                        survivors.append((name,j,D,a,x,y))
                print('j, gap, D, z, A, x, y, CRT compatible',j,h,D,z,a,x,y,ok)
    assert survivors==[(side,1235,17,2021,138663,2003) for side in ['N','M']]

def five(p):
    cert(p)
    assert p%19 in base[p%L]
    for q in range(3,20,4):
        for f in (1,2,6):
            n=(p*q+1)//4 if f==2 else (p+q)//4
            assert (-p if f==6 else -1)%q not in reach(q,ff(n))
            assert next(pairs(p,q,f),None) is None

def cases():
    p=240410682961
    five(p)
    assert (113,265941021,11562658,2) in pairs(p,23,1)
    print('counterexample',p,'shift 23',triple(p,1,(113,265941021,23)))
    assert (6582,22287086140165,702413,13) in pairs(p,71,6)
    print('F2 at d=71',triple(p,6,(6582,13,71)))
    for p,a,d,j in [(9569130723601,29,123,7),(55463325790321,218,56751,71)]:
        five(p)
        assert (p+j)%(4*a)==0
        if a==29:assert (p*83+1)%(4*a)==0
        print('reuse',p,'N',j,'A',a,'triple',triple(p,6,(a,143,d)))
    p=21897592147903921
    five(p)
    assert (p*1235+1)%(4*2021*17)==0 and (4*2021**2*17+1)//2003==138663
    print('sharp at 1235',p,triple(p,6,(2021,17,2003)))
    assert next(pairs(p,23,2),None)
    # Sharp lower bound 16D+3 for the unrestricted classes.
    for side,d in [('N',2303),('M',107)]:
        m=4*111*5
        b,M=map(int,crt([24,m],[1,-d]))
        p=next(b+M*i for i in range(1,100) if isprime(b+M*i))
        cert(p)
        assert (p+83 if side=='N' else p*83+1)%m==0
        print('sharp at 83',side,p,triple(p,6,(111,5,d)))

def cubic():
    for i in range(3):
        k=1+228*19*L*i
        z=(1001*k*k-57)//4
        g=(1+7*z)//57
        assert g*228==7007*k*k-395 and g%(19*L)==29
        a=k*g
        d=7+4*g
        q=(1+4*g*z)//7
        assert q*d==572*a*a+1 and gcd(572*a,19*L)==572
        for b,ts in base.items():
            for t in ts:
                # Choose C=1 modulo A as well, producing primitive rows.
                p,m=map(int,crt([L,19,572*a*a],[b,t,572*a-d]))
                assert m==lcm(19*L,572*a*a) and gcd(p,m)==1
                assert gcd(a,(p+7)//4)==g and gcd((p+d)//(572*a),a)==1
                triple(p,6,(a,143,d))
        print('cubic index',i,'K',k,'A',a,'gcd',g,'all eleven progressions')

if __name__=='__main__':
    fixed()
    overlap()
    cases()
    cubic()
