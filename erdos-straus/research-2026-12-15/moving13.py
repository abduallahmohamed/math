"""Test Q <= sqrt(p) with D any multiple of 13. Stop at the first miss."""
from math import gcd, isqrt
from d143 import factors64, ds
from dual import dual
from reuse143 import five
from sympy import isprime

def first(p):
    assert isprime(p) and (p+19)%52==0
    X,Y=(p+19)//52,(11*p+1)//52
    stop=(isqrt(p)-11)//52+1
    for start in range(1,stop,64):
        js=range(start,min(start+64,stop))
        vs=[Y+p*j for j in js]
        for j,v,fs in zip(js,vs,factors64(vs)):
            Q=11+52*j
            hits=[z for z in ds(fs+fs) if z%Q==4+19*j]
            if not hits:continue
            h=min(hits)
            assert h<=v and v*v//h in hits
            i=(h-4-19*j)//Q
            u=X+i
            assert i>0 and h==Q*u-v and u*u%h==0
            g=gcd(h,u)
            a,b,c,D=h//g,v//g,u//g,13*g*g//h
            assert D%13==0 and dual(p,a,b,c,D)[:2]==(Q,19+52*i)
            return j,Q,19+52*i,D,a,b,c

if __name__=='__main__':
    print('p j Q d D A B C')
    for p in [169807029841,240410682961,430206048721,550179982801,634187106001,697478334001]:
        five(p)
        row=first(p)
        if row is None:
            print(p,'MISS through',isqrt(p))
            break
        print(p,*row,flush=True)
