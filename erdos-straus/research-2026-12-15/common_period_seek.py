"""Construct a true composite-Q miss, not a counterexample to the conjecture."""
from sympy import isprime,primerange
from math import prod,gcd
P=[3,5,7,13,23]
q=prod(P)
def key(x):
    return (x%3,x%5,pow(x,3,7),pow(x,3,13),pow(x,11,23))
unit=key(1)
def make():
    tags=[(1,3,1,12,1),(2,2,1,1,1),(1,2,6,1,1),(2,2,6,1,1)]
    inert=(2,1,6,12,22)
    needed=set(tags+[inert])
    least={}
    products={1}
    block=[]
    for r in primerange(7,100000):
        if q%r==0:continue
        k=key(r)
        if k in needed:least[k]=r;needed.remove(k)
        if k==unit and len(products)<99:
            new={x*pow(r,i,q)%q for x in products for i in (0,1,2)}
            if len(new)==min(99,3*len(products)) or (len(products)==81 and len(new)==99):
                block.append(r);products=new
        if len(products)==99 and not needed:break
    print('block',block,len(products),'tags',least,flush=True)
    assert len(products)==99 and len(block)<=6
    cycle=[least[k] for k in tags]
    a=least[inert]
    core=prod(block)**4*prod(cycle)*a
    assert gcd(core,6*q)==1
    b=(q+1)//4*pow(core,-1,6*q)%(6*q)
    assert key(b)==inert and gcd(b,6*q)==1
    print('cycle',cycle,'a',a,'b base',b,flush=True)
    # Impose large certified divisors of both x-1 and p-1 by CRT.
    from sympy.ntheory.modular import crt
    X=2**210
    Y=3**210
    x0,step=map(int,crt([6*q,X,q*Y],[b,1,(q+1)*pow(4*core,-1,q*Y)]))
    assert x0%(6*q)==b and (x0-1)%X==0
    p0=(4*core*x0-1)//q
    stride=4*core*step//q
    assert p0%24==1 and (p0-1)%Y==0 and stride%Y==0
    for i in range(2000000):
        x=x0+step*i
        p=p0+stride*i
        if isprime(x) and isprime(p):
            print('found',i,x,p,flush=True)
            assert x<X**3 and p<Y**3
            return x,p
    raise ValueError('no prime candidate')
if __name__=='__main__':make()
