"""Check both exact missed-Q implications without enumerating every label."""
from fractions import Fraction as Fr
from math import gcd
from gap_transfer import cert, check, divs, ff, gap_rows, info, upper
from shared13 import reach


def retained(p,q,t):
    cert(p)
    cert(t)
    assert p%24==1 and 3<=q<4*t and q%4==3 and t>2
    w,rem=divmod(p*q+1,4*t)
    assert not rem and not gap_rows(p,q)
    nu=next(i for i in range(2,p) if pow(i,p//2,p)==p-1)
    rows=[]
    cuts=[]
    for u in range(p//(4*t)+1,p//(2*t)+1):
        f=4*t*u-p
        z=q*u-w
        assert 2<=z<w and f*q==4*t*z+1 and t*u*u%z
        base=Fr((w+z)**2,4*q*z)
        strong=base-Fr(q,4)-Fr(1,4*z)
        loose=q*z+base/nu-Fr(1,4*z)
        cuts.append((z,strong,loose))
        for k in divs(t*u*u):
            Q,rem=divmod(4*t*k+1,f)
            if rem:continue
            check(p,f,Q)
            L=q*k-z*Q
            assert L>=1 and Q==q+4*t*L and k==z+f*L
            assert base>nu and t<q*w+Fr(w*w,q)
            if u*u%k==0:
                assert f+z<=k<=u*u and t<=strong
                rows.append((f,Q,'strong',t==strong,z))
            else:
                assert k%t==0
                j=k//t
                assert u*u%j==0 and nu*j<=u*u
                assert f*(q*j-4*z*L)==4*z*z+j and t<=loose
                rows.append((f,Q,'loose',t==loose,z))
    if cuts:
        assert max(a for _,a,b in cuts)==cuts[0][1]
        assert max(b for _,a,b in cuts)==max(cuts[0][2],cuts[-1][2])
    print('p q t w nu',p,q,t,w,nu,'rows',rows,'z count',len(cuts),
          'bound excludes both',bool(cuts and max(max(a,b) for _,a,b in cuts)<t))
    return rows


def sides(p,qs):
    cert(p)
    for q in qs:
        assert (-p)%q not in reach(q,ff((p+q)//4))
        assert (-1)%q not in reach(q,ff((p*q+1)//4))


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    assert (75,71,'strong',True,46) in retained(409,27,11)
    assert retained(23689,3,109)==[(291,44911,'loose',True,2)]
    p=555361
    sides(p,[3,7,11])
    assert not upper(p) and ff((11*p+1)//4)==[3,541,941]
    assert not retained(p,11,541) and not retained(p,11,941)
    check(p,15,55)
    p=24552721
    assert p%720==1 and p%11==6 and p%23==14
    sides(p,[27,31])
    assert not upper(p)
    assert not retained(p,31,4324627)
    assert ff((31*p+1)//4)==[2,2,11,4324627]
    # Residue controls only, not evidence of a global miss.
    p=7651603322501041
    sides(p,list(range(3,36,4)))
    assert p%720==1 and p%11==2 and p%23==5
    assert ff((p+31)//4)==[2,2,11,43475018877847]
    assert -p%39 in reach(39,ff((p+39)//4))
    print('misses through 35',p,'d=39 works')
