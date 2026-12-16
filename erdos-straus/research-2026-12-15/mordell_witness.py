"""Give a certificate from the four catalogues for an eligible p."""
from mordell_hybrid import C,L,tables,catalogue,triple
from mordell_sign import rows,actual,cert,check
import sys
def solve(p):
    if p%840 not in C:raise ValueError("outside six classes")
    cert(p)
    T=[pair for m in (L,840*23,840*31,840*47) for pair in tables(m)]
    for kind in (1,2):
        for m,U in T:
            if U.get(p%m,0)&kind:
                i,t=catalogue(m)[1][p%m,kind]
                d=triple(p,i,t)
                if kind==1:
                    x,y=[u for u in d if u%p]
                    z,=[u for u in d if u%p==0]
                    f,Q=4*x-p,(4*(z//p)-1)//p
                    assert check(p,f,Q)==(x,y,z)
                    return ('ordinary',i,t,f,Q,d)
                return ('two multiples',i,t,d)
    for side,q,g in rows(p%840):
        out=actual(p,side,q,g)
        if out:return ('sign',*out,check(p,*out))
    return ('unresolved by four catalogues and listed sign rows',)
if __name__=='__main__':
    for x in sys.argv[1:]: print(x,solve(int(x)))
