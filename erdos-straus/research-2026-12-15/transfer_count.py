"""Check exceptional and ordinary fourth-test equations on explicit inputs."""
from math import gcd,isqrt
from sympy import isprime
from monotone_seed import check

def inspect(p,d,q,f,m):
    assert p%24==1 and isprime(p) and q>d*d and gcd(q,p)==1
    c=(p*p+4*q)//f
    assert f*c==p*p+4*q and f<=c and (p+f)%(4*q)==(p+c)%(4*q)==0
    if m:
        n,k,l=[a//(4*q) for a in (d*p+1,d*f-1,d*c-1)]
        assert (d*p,d*f,d*c)==(4*n*q-1,4*k*q+1,4*l*q+1)
    else:
        n,k,l=[a//(4*q) for a in (p+d,f-d,c-d)]
        assert (p,f,c)==(4*n*q-d,4*k*q+d,4*l*q+d)
    z=n*n-k*l
    N=(p+f)//4
    H=N*N//q
    check(p,f,(4*H+1)//f)
    if not m and k==0:
        assert f==d
        return 'direct N'
    assert k>0 and z>=0
    if m:
        assert (n+k)**2==4*q*k*z+d*d*k+z
        if z==0:
            a=isqrt(k)
            assert a*a==k and n==a*(d-a)
            assert (n*q)**2%(k*q)==0 and d*f==4*k*q+1
            check(p,f,d)
            return 'direct M'
    else:
        assert z>0 and d*(n+k)**2==4*q*k*z+k+d*z
    assert gcd(k*z,d*d*k+z if m else k+d*z)<=d*d*gcd(k,z)**2
    return 'M' if m else 'N'

if __name__=='__main__':
    for tag,p,d,q,f,m in [('direct N',337,3,17,3,False),('direct M',337,7,59,135,True),
                           ('M',601,3,11,15,True),('N',1801,3,11,135,False)]:
        assert inspect(p,d,q,f,m)==tag
        assert (p*p+4*q)%(f+4*q)!=0
        print(tag,p,d,q,f)
