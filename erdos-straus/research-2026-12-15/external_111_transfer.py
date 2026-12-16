"""Use the proved large-prime criterion in initial-condition.md at d=111."""
from math import gcd
from closure_check import cert, divs, ff
from monotone_seed import info, check, step
from external_111 import classes
d=111

def cases():
    retained=[]
    for b in range(1,6):
        u=2*5**b
        for t in divs(u*u):
            if t%3!=2:continue
            c=-4*t%37
            if c not in classes:continue
            if any((pow(2,i,37)*pow(5,j,37)*c+1)%37==0
                   for i in (-1,0,1) for j in range(-b,b+1)):continue
            f=d+4*t
            assert gcd(f,u*t)==1
            blockers=[r for r in set(ff(f)) if r<37 and (pow(d,r//2,r)!=1 or (d-1)%r==0)]
            print('b,c,t,f,blocked by',b,c,t,f,sorted(blockers))
            if not blockers:retained.append((b,c,t))
    assert retained==[(1,17,5),(5,15,7812500)]

def test(p,b,t):
    assert p%24==1 and p%37 in classes
    cert(p)
    cert((p-1)//24)
    assert next(i for i in range(2,38) if pow(i,p//2,p)==p-1)==37
    u=2*5**b
    r=(p+d)//(4*u)
    cert(r)
    assert 4*u*r==p+d and r>d*(d*d+1)*u*u
    assert not any((4*h+1)%d==0 for h in divs((u*r)**2))
    assert [v for v in divs(u*u) if (u*r+v)**2%d==0 and
            (u*u*r//v+2*u)%(d+4*v)==0]==([t] if t else [])
    if b==1:
        s=(d*p+1)//40
        cert(s)
        assert 40*s==d*p+1 and s>200*d
        assert not any((4*h+1)%d==0 for h in divs((10*s)**2))
        assert not any((v+p)%(4*d)==0 for v in divs(10))
        print('excluded M prime',s)
    if t:
        f=d+4*t
        assert (p-d)%f==0
        H=((p+f)//4)**2//(d*t)
        Q=(4*H+1)//f
        assert (p*Q+1)%(4*r)==0
    else:
        f,Q=55,3
        assert all(gcd(v,r*s)==1 for v in check(p,f,Q))
    check(p,f,Q)
    z=next(v for v in [2,3,5,37,41] if info(p,f,Q)[-1]%v==0)
    assert step(p,(f+4*z,Q+4*z),z,1)==(f,Q)
    print('p, N prime, retained, exit, step prime',p,r,bool(t),f,Q,z)

if __name__=='__main__':
    cases()
    test(46640097529,1,5)
    test(428910497703363924889,5,7812500)
    test(13613298169,1,0)
