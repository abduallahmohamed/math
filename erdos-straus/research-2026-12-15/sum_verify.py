"""Finite certificate. Does not assume or prove simultaneous prime values."""
from sum_profile import pairs,primes,a0,T,part
from profile_block import cert,forms
from prefix_exit import divs,check,ff,cert as prime
from shared13 import reach
from math import gcd,prod,lcm
from pathlib import Path

def conditional():
    x=int(Path('sum_seed.txt').read_text())
    P=prod(primes)
    M=lcm(T*P,*[4*b*k*part(x*b+k,P) for b,k in pairs])
    while M%169==0:M//=13
    a=x+M
    assert a%T==a0 and a%281801520==143271361
    assert len(pairs)==719 and len(set(pairs))==719
    data=cert(a0,T)
    assert data
    linear=[]
    for (name,y,z),(h,u,v) in zip(forms(a,T),data,strict=True):
        assert y%h==z%h==0 and gcd(y//h,P)==1
        if name=='plus':assert h==26
        if name not in ['p','plus','add','mul']:
            q=int(name[1:])
            assert gcd(q,y)==1 and z//h%q==0 and y//h%q==u%q
            target=(-a if name[0]=='N' else -1)%q
            assert target not in reach(q,ff(h)+[y//h])
        if name in ['plus','add','mul']:
            mod=4 if name=='plus' else 8
            assert z//h%mod==0 and all(t%mod!=mod-1 for d in divs(h) for t in (d,d*y//h))
        linear.append((y//h,z//h))
    assert (a-1)%720==T%720==0
    linear.append(((a-1)//720,T//720))
    D=lcm(T*P,*[4*b*k*part(a*b+k,P)*P for b,k in pairs])
    assert part(D,P)==D
    F=[(u,v*(D//T)) for u,v in linear]
    tests=0
    for b,k in pairs:
        y=b*a+k
        h=part(y,P)
        m=4*b*k
        assert D%(m*h*P)==0
        for d in divs(h):
            assert (d+a)%m and (y//d+a)%m
            tests+=2
        F.append((y//h,b*(D//h)))
    assert len(F)==740
    for u,v in F:
        assert gcd(u,P)==1 and v%P==0 and gcd(u,v)==1 and part(v,P)==v
    print('parent',a%281801520,'forms',len(F),'distinct',len(set(F)),'sums',len(pairs),'divisor checks',tests)
    print('a',a)
    print('D',D)
    print('predicates for Dickson verified, simultaneous primality conditional')

def concrete():
    p=1237459129;L=51560797
    prime(p);prime(L)
    assert p==24*L+1 and p>152*24**5
    count=0
    for d in divs(24):
        for b in range(1,d):
            k=d-b
            if gcd(b,k)>1:continue
            count+=1
            assert all((p+f)%(4*b*k) for f in divs(p*b+k))
    assert count==23
    b,k,f=2,3,8903
    s=(p+f)//(4*b*k);Q=(4*s*b*b+1)//f
    assert p+f==4*s*b*k and 4*s*b*b+1==f*Q
    print('sum failure',p,L,count,'hit',b,k,f,Q,check(p,f,Q))
    p=20814238969;prime(p)
    k=7;s=11;h=44*k-1;f=(44*k*k+1)*(h*h+44)//3;b=f+h*k+1
    assert p==h*(b+k)+1 and gcd(b,k)==1 and p+f==4*s*b*k
    Q=(44*b*b+1)//f
    print('height control',p,h,b,k,f,Q,check(p,f,Q))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    concrete()
    conditional()
