"""Search a specified square class, with no assumed successful state."""
from math import isqrt
from prefix_exit import cert,check,divs,targets
from lift_gap import S,base
from sympy import isprime

def bound(p,s,q):
    return isqrt((q*p+1)//(4*s*(q-1)))

def rows(p,s,q,stop=None):
    assert q>=3 and p%4==1
    h=bound(p,s,q)
    if stop is not None:h=min(stop,h)
    for m in range(1,h+1):
        for side,z in [('b',1),('k',p)]:
            for f in divs(z*z+4*s*m*m):
                if f>=p or (f+p)%(4*s*m):continue
                j=(p+f)//(4*s*m)
                if j<m or j==m and side=='k':continue
                b,k=(m,j) if side=='b' else (j,m)
                Q,rem=divmod(4*s*b*b+1,f)
                assert not rem
                if Q<q:continue
                assert f*Q==4*s*b*b+1 and f+p==4*s*b*k and b<=k*Q-b
                check(p,f,Q)
                yield m,side,f,Q,b,k

def controls():
    for p in [73,97,241,1201]:
        orig=[(f,Q,(f*Q-1)//4) for f,Q in targets(p) if f<p]
        for s in {1,11,23}|{d for _,_,h in orig for d in divs(h) if isqrt(h//d)**2*d==h}:
            for q in [3,7,27,71]:
                old={(f,Q) for f,Q,h in orig if Q>=q and (v:=isqrt(h//s))**2*s==h and (p+f)%(4*s*v)==0}
                new={(f,Q) for _,_,f,Q,_,_ in rows(p,s,q)}
                assert new==old
        print('checked',p,len(orig),'smaller orientations')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    controls()
    for p in [9264103016401]+[next(a+j*S for j in range(100) if isprime(a+j*S)) for a in base]:
        cert(p)
        for s in (11,23):
            q=-pow(p,-1,4*s)%(4*s)
            assert q in [27,87]
            t=next(rows(p,s,q),None)
            print('p s q bound first',p,s,q,bound(p,s,q),t,flush=True)
