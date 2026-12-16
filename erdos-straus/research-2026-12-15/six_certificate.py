"""Give exact denominators from the enlarged congruence menu or extra factor tests."""
from mixed_six import P,E
from mordell_hybrid import C,L,tables,catalogue,div,triple
from mordell_sign import rows,actual
from shared13 import cert,ff
from class121_13 import rule
from least43gap import check
from six_progress import rules
from math import gcd
import sys

def solve(p,extra=True):
    a=p%840
    if a not in C:raise ValueError('outside six classes')
    cert(p)
    if a==121 and pow(p,6,13)==12:
        return ('class121',*rule(p))
    if a==1 and p%19 in (2,10):
        for q,h,b,x,y in rules:
            if p%b==(x if p%19==2 else y):
                i=(4*h+1)//q
                f,Q=(q,i) if (p%19==10)==(q==47) else (i,q)
                return 'fixed',f,Q,check(p,f,Q)
    other=None
    for m in [6*L]+[840*t*q for t in P for q in E]:
        for step,U in tables(m):
            mask=U.get(p%step,0)
            if not mask:continue
            k=1 if mask&1 else 2
            i,args=catalogue(step)[1][p%step,k]
            xyz=triple(p,i,args)
            if k==1:
                x,y=[j for j in xyz if j%p]
                z,=[j for j in xyz if j%p==0]
                f,Q=4*x-p,(4*(z//p)-1)//p
                assert check(p,f,Q)==(x,y,z)
                return 'ordinary',f,Q,xyz
            other=('two multiples',i,args,xyz)
    if other or not extra:return other
    for s,q,b in rows(a):
        hit=actual(p,s,q,b)
        if hit:return 'ordinary factor row',*hit,check(p,*hit)
    # Exact N tests using a single nonsquare factor and the forced content.
    for q,b in {121:[(47,42)],169:[(31,10)],289:[(31,10),(47,42)],361:[(59,105)]}.get(a,[]):
        w=(p+q)//4
        assert w%b==0
        for r in ff(w//b):
            if pow(r,q//2,q)!=q-1:continue
            for h in div(b*b):
                if (4*h*r+1)%q==0:
                    Q=(4*h*r+1)//q
                    return 'ordinary negative factor',q,Q,check(p,q,Q)
                if (r*h+b)%q==0:
                    g=gcd(h,b)
                    x,y=r*(h//g),b//g
                    assert w%(x*y)==0 and (x+y)%q==0
                    return 'two multiples',1,(x,y,q),triple(p,1,(x,y,q))
            raise AssertionError('missing repair')
    for u,c in [(2,1),(1,2),(2,3)]:
        for d in div(u*p+c):
            if (p+d)%(4*u*c):continue
            v=(u*p+c)//d
            Q,rem=divmod(u+v,c)
            assert not rem
            return 'split',d,Q,check(p,d,Q)
    return None

if __name__=='__main__':
    for value in sys.argv[1:]:
        p=int(value)
        print(p,solve(p) or 'outside this menu')
