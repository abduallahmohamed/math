"""Try all Q, dropping the original divisor condition on the multiplier."""
from sympy import divisors
from new_shift import setting,split
from fixed_d_axes import verify

def options(p,s):
    y=(s+1)//14
    for u in sorted(set(divisors(41*y))|set(divisors(3*s))):
        a=8*u
        for q in divisors(p+4*a*a):
            b,rem=divmod(p+q,4*a)
            if rem:continue
            row=(q,min(a,b),max(a,b),(a+b)//q,1)
            verify(p,1,row)
            yield u,row

if __name__=='__main__':
    for p,s in ((4343329,92693),(33879073,723029)):
        setting(p,41,s)
        assert (p%512,p%7,p%41,p%3)==(33,4,35,1)
        assert p%1681 not in (240,281,1511,1675)
        narrow=list(split(p,41,s))+list(split(p,s,41))
        wide=list(options(p,s))
        assert bool(narrow)==bool(wide)==(p==33879073)
        print('p',p,'lift',p%1681,'s',s,'narrow',narrow,'all shifts',wide)
    p=4343329
    q,a,D=543,4,2
    b=(p+q)//(4*a*D)
    row=q,a,b,(a+b)//q,D
    verify(p,1,row)
    print('AD=8 with D=2',row)

def first_repartition(p,s):
    # n=AD can now be any divisor of either product, and either family is allowed.
    for n in sorted(set(divisors(328*((s+1)//14)))|set(divisors(24*s))):
        for D in divisors(n):
            if D>=82:break
            a=n//D
            for f in (1,2):
                for m in divisors((p if f==1 else 1)+4*a*n):
                    v,r=divmod(p+m,4*n)
                    if r:continue
                    if f==1:
                        q,b,c=m,v,(a+v)//m
                    else:
                        q,c=(1+4*a*n)//m,v
                        b=q*c-a
                    row=q,min(a,b),max(a,b),c,D
                    verify(p,f,row)
                    return f,row

if __name__=='__main__':
    from sympy import isprime
    from sympy.ntheory.modular import crt
    from collections import Counter
    p0=int(crt([512,7,41,3],[33,4,35,1])[0])
    count=Counter()
    for k in range(1000):
        p=p0+512*7*41*3*k
        s=(7*p+1)//328
        if p%1681 in (240,281,1511,1675) or not isprime(p) or not isprime(s):continue
        setting(p,41,s)
        hit=first_repartition(p,s)
        if not hit:
            print('repartition miss',p,s)
            break
        count[hit[0]]+=1
    print('finite repartition check, final k',k,'first hits by family',sorted(count.items()))
