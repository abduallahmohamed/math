"""A certificate for failure of |k-b| dividing p+1 in a specified branch."""
from math import gcd,isqrt
from prefix_exit import cert,divs,ff,check,targets
from lift_gap import S,base

def small(p,d,nu):
    # For d=1,2. If p+1=2L for L prime, no odd part of d contributes to f.
    cut=isqrt((p-1)//(2*nu))
    limit=(isqrt(d*d+4*((p-1)//(2*nu)))-d)//2
    assert limit*(limit+d)<=cut*cut+2*cut and 2*nu*limit*(limit+d)<p<=2*nu*(limit+1)*(limit+1+d)
    counts=[0,0]
    for j in range(1,limit+1):
        if gcd(d,j)>1:continue
        W=4*j*(j+d)
        m=-p%W
        for b,k in ((j,j+d),(j+d,j)):
            T=p*b+k
            C=T//(T&-T)
            assert gcd(C,W)==1
            if C<W*W:
                counts[1]+=1
                if C%m==0 and m<p:return (b,k,m),counts
                y=C*pow(m,-1,W)%W
                if C%y==0 and C//y<p:return (b,k,C//y),counts
            else:
                counts[0]+=1
                for f in divs(C):
                    if f<p and f%W==m:return (b,k,f),counts
    return None,counts

def large(p,d):
    for k in range(1,2*d):
        b=k+d
        for Q in range(3,(2*b-1)//k+1,4):
            B=k*Q-b
            if B<=0:continue
            if (p*Q+1)%(4*b*B)==0:
                return b,k,Q
    return None

def verify(p):
    cert(p);cert((p+1)//2)
    nu=next(i for i in range(2,p) if pow(i,p//2,p)==p-1)
    assert nu>=4 and p%24==1
    print('prime parent nu',p,p%S,nu,flush=True)
    for d in (1,2):
        row,c=small(p,d,nu)
        print('gap,small,counts,large',d,row,c,large(p,d),flush=True)
        if row:
            b,k,f=row
            s=(p+f)//(4*b*k)
            Q=(4*s*b*b+1)//f
            print('found',b,k,s,f,Q,check(p,f,Q))
            return False
        assert not large(p,d)
    return True
if __name__=='__main__':
    if not __debug__: raise RuntimeError('enable assertions')
    for p,b,k,f in [(2132458561,1,3,359),(2394610786801,5,7,5899)]:
        cert(p)
        s=(p+f)//(4*b*k)
        Q=(4*s*b*b+1)//f
        assert (p+1)%abs(k-b)==0 and (p+f)==4*s*b*k
        print('positive',p,b,k,s,f,Q,check(p,f,Q))
    assert verify(1201)
    diffs=[]
    for f,Q in targets(1201):
        N=(1201+f)//4;H=(f*Q-1)//4
        a=gcd(N,H)
        diffs.append(abs(H-N)//a)
    assert len(diffs)==14 and all(d and 1202%d for d in diffs)
    print('all differences',diffs)
    p=5180558176081
    assert p%S in base
    print('obstruction',verify(p))
