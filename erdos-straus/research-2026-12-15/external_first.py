"""Sharp small-label cutoff in the ten classes. Exact integer replay."""
from math import gcd
from closure_check import cert,ff,divs
from monotone_seed import check,step
S={2,3,5,37}
p=231776025707209

def analyze(f,Q):
    N=(p+f)//4
    M=(p*Q+1)//4
    H=(f*Q-1)//4
    g=gcd(N,H)
    h=M*M//H
    F=4*N*M//H-p
    assert (F*Q-1)//4==h==(g*g//H)*(M//g)**2
    check(p,f,Q)
    check(p,F,Q)
    r=min(ff(g))
    assert step(p,(f+4*r,Q+4*r),r,1)==(f,Q)
    a,b=[sorted(set(ff(t))-S) for t in [H,h]]
    return H,F,a,b

if __name__=='__main__':
    assert p%24==1 and p%37==24
    for v in (p,(p-1)//24,4457917097,67,97):cert(v)
    assert (p+15)//4==2*67*97*4457917097
    assert next(i for i in range(2,38) if pow(i,p//2,p)==p-1)==37
    for q,d in [(3,1),(7,2),(11,15),(23,12)]:
        assert {(r*r)%q for r in range(1,q)}=={r%q for r in divs(d*d)}
        assert (p+q)%(4*d)==(p*q+1)%(4*d)==0
    for q in range(3,100,4):
        found=False
        for side,W in [('N',(p+q)//4),('M',(p*q+1)//4)]:
            hits=[t for t in divs(W*W) if (4*t+1)%q==0]
            print(q,side,'W',sorted(ff(W)),'hits',len(hits))
            if q<=15:assert len(hits)==(8 if (q,side)==(15,'N') else 0)
            for t in hits:
                f,Q=(q,(4*t+1)//q) if side=='N' else ((4*t+1)//q,q)
                H,F,a,b=analyze(f,Q)
                if q<=15:assert len(a)>=2 and len(b)>=2
                print('f Q H',f,Q,H,'outside',a,b)
                if min(len(a),len(b))<=1:
                    found=True
                    print('one outside prime at',q,'orientation',f if len(a)<=1 else F,Q)
                    break
            if found:break
        if found:break
    assert found and q==23
