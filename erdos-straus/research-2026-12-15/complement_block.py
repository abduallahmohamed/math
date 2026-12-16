"""Finite local checks only. Simultaneous primality is a separate hypothesis."""
from profile_block import cert,step,Path,S,base,gcd,divs
from sympy import primerange, jacobi_symbol
from math import prod
from prefix_exit import ff

def test(a,T):
    F=cert(a,T)
    assert F
    polys=[(v,z,0) for h,v,z in F]
    forced={}
    for y in range(1,29):
        assert T%(4*prod(set(ff(y))))==0 and gcd(a,y)==1
        if jacobi_symbol(y,a)==1:continue
        assert jacobi_symbol(y,a)==-1 and prod(set(ff(y)))==y
        h=gcd(a*a+4*y,T)
        assert all((a+d)%(4*y) for d in divs(h))
        forced[y]=h
        polys.append(((a*a+4*y)//h,2*a*(T//h),T*(T//h)))
        x,b,c=polys[-1]
        assert gcd(x,gcd(b,c))==1 and b*b-4*x*c<0
    deg=20+2*len(forced)
    free={}
    for l in primerange(2,deg+1):
        n=next(i for i in range(l) if all((x+b*i+c*i*i)%l for x,b,c in polys))
        if n:free[int(l)]=n
    print('parent,a,Y:h,total degree,nonzero choices',a%S,a,forced,deg,free)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    reps=[int(r.split()[3]) for r in Path('profile_block.log').read_text().splitlines() if r.startswith('parent ')]
    assert [a%S for a in reps]==list(base)
    for a in reps:test(a,48*step)
