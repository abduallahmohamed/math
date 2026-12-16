"""Test the CRT cap and monotonicity of whole-remainder reach sets."""
from math import prod
from sympy import primerange
from sympy.ntheory.modular import crt
from omission import factors

def subroots(q,b,m):
    return [(b+q)%m==0,(q*b+1)%m==0]

def cap(p,K,r=None):
    mods=[];res=[]
    for l in sorted(set(primerange(2,K+1))|({r} if r else set())):
        m=l
        while m*l<=K:m*=l
        if l==2:m*=2
        depth=m*(4 if l==2 else l)
        def avoid(b):
            return all(not any(subroots(q,b,depth)) for q in range(3,K+1,4))
        b=p%depth
        if not avoid(b):
            step=m
            if l==2 and all(any(any(subroots(q,u,2*m)) for q in range(3,K+1,4))
                            for u in range(b%m,2*m,m)):
                step=2*m
            elif l==2:
                b=next(u for u in range(b%m,2*m,m) if all(not any(subroots(q,u,2*m)) for q in range(3,K+1,4)))
                step=2*m
            b=next(x for x in range(b%step,depth,step) if avoid(x))
        mods.append(depth);res.append(b)
    return tuple(map(int,crt(mods,res)))

def reach(q,rs):
    s={1}
    for r in rs:s={x*y%q for x in s for y in [1,r,pow(r,-1,q)]}
    return s

def controls():
    changed=proper=count=0
    for K in (7,11,15,19,23,31,55):
        for p in primerange(73,2500):
            if p%24!=1:continue
            b,A=cap(p,K)
            assert b%24==1
            changed+=b!=p%A
            for q in range(3,K+1,4):
                assert (b-p)%q==0
                for w,v in [((p+q)//4,(b+q)//4),((q*p+1)//4,(q*b+1)//4)]:
                    count+=1
                    f=factors(w)
                    old=reach(q,f)
                    H=[]
                    for l in primerange(2,K+1):
                        while v%l==0:
                            H.append(l);v//=l
                    assert w%prod(H)==0
                    new=reach(q,H+[v])
                    assert new<=old
                    proper+=new!=old
    assert changed and proper
    assert (7*23-1)%32==0 and (7*23-1)%64!=0
    assert all(any(any(subroots(q,b,64)) for q in (7,23)) for b in [25,57])
    print('branches, changed CRT states, strict subset cases',count,changed,proper)
    # Outside prime r>K on N(15), M(19), checked only for divisibility preservation.
    for p in primerange(73,50000):
        if p%24==1 and (p+15)%71==0:
            b,A=cap(p,19,71)
            assert (b+15)%71==(19*b+1)%71==0
            print('extra prime control',p,71)
            break
    else:raise AssertionError

if __name__=='__main__':controls()
