"""Uniform d,Q from a progression. Two residues suffice for each H."""
from math import gcd, isqrt, prod
from quotient_25_chain import data, factor, ff

def run(p,S):
    assert S%4==0 and gcd(p,S)==1
    factors=ff(S//4)
    powers=[(l,factors.count(l)) for l in sorted(set(factors))]
    counts=[0,0]
    hits=set()
    def visit(i,D,bs):
        if i<len(powers):
            l,e=powers[i]
            visit(i+1,D,bs)
            more=bs+[b*l for b in bs]
            for k in range(e):
                D*=l
                visit(i+1,D,more)
            return
        m=4*D
        small=[(-p%m,True),(-pow(p,-1,m)%m,False)]
        counts[0]+=1
        for b in bs:
            H=D*D//b
            N=4*H+1
            counts[1]+=1
            for x,first in small:
                if x*x>N or N%x:continue
                d,Q=(x,N//x) if first else (N//x,x)
                assert d%4==Q%4==3 and d*Q==N and (p+d)%m==0 and S%m==0
                assert all(((p+j*S+d)//4)**2%H==0 for j in (0,1,2))
                hits.add((d,Q))
    visit(0,1,[1])
    assert counts==[prod(e+1 for l,e in powers),prod(2*e+1 for l,e in powers)]
    return counts,sorted(hits)

def brute(p,S):
    out=[]
    for H in range(1,(S//4)**2+1):
        if (S//4)**2%H:continue
        for d in range(3,4*H+2,4):
            Q,r=divmod(4*H+1,d)
            if not r and Q%4==3 and all(((p+j*S+d)//4)**2%H==0 for j in range(H)):
                out.append((d,Q))
    return sorted(out)

if __name__=='__main__':
    for S in range(4,45,4):
        for p in range(1,S,4):
            if gcd(p,S)==1:assert run(p,S)[1]==brute(p,S)
    assert (7,3) in run(73,20)[1] and (3,7) in run(77,20)[1]
    assert not run(1,20)[1]
    print('controls, stride 20 and residues 13,17,1',*[run(p,20)[1] for p in (73,77,1)])
    for third in (False,True):
        for i,(y,p,k) in enumerate(data[third]):
            a=factor(i,third)
            mod=2*82162080
            step=mod//gcd(39*a,mod)
            assert step*200//gcd(step,200)==2340800
            S=39*a*2340800//2
            assert 2*p+25==39*a*y
            counts,hits=run(p%S,S)
            assert not hits
            print('third,i,p0,S,D count,H count,uniform pairs',int(third),i,p%S,S,*counts,hits)
            for j in (0,1):
                counts2,hits2=run(p%S+j*S,2*S)
                assert not hits2
                print('parity refinement',j,*counts2,hits2)
