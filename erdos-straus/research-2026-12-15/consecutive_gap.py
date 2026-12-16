"""Test whether |b-k|=1 is enough when s is unrestricted. Stop on first obstruction."""
from paired_height import divs,cert,check,isqrt,S,base,isprime
from prefix_exit import ff

def hits(p):
    # All p in this branch have least positive nonsquare 11.
    assert p%S in base and next(r for r in range(2,p) if pow(r,p//2,p)==p-1)==11
    for j in range(1,isqrt(p//22)+1):
        d=4*j*(j+1)
        for b,k in [(j,j+1),(j+1,j)]:
            if j<500:fs=divs(p*b+k)
            else:fs=range(d*max(11,p//d+1)-p,p,d)
            for f in fs:
                if f>=p or (p+f)%d or (p*b+k)%f:continue
                s=(p+f)//d
                Q,r=divmod(4*s*b*b+1,f)
                assert not r
                check(p,f,Q)
                yield b,k,s,f,Q

def test():
    for j in range(80):
        for a in base:
            p=a+S*j
            if not isprime(p):continue
            if not all(r%8 in [1,3] for k in (p+2,2*p+1) for r in ff(k)):continue
            if not all(r==2 or r%4==1 for r in ff(p+1)):continue
            cert(p)
            out=next(hits(p),None)
            print('p,first',p,out,flush=True)
            if not out:return p

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    cert(base[0])
    print('positive control',base[0],next(hits(base[0])))
    p=test()
    if p:
        for f in range(3,200,4):
            g=next((h for h in divs(((p+f)//4)**2) if (4*h+1)%f==0),None)
            if g:
                Q=(4*g+1)//f
                print('alternative',p,f,Q,check(p,f,Q))
                break
        assert p==2132458561
        # Independent check using the entire s interval. No character bound.
        count=0
        for j in range(1,isqrt(p//2)+1):
            d=4*j*(j+1)
            if j<=250:
                for b in (j,j+1):
                    for f in divs(p*b+2*j+1-b):
                        assert f>=p or (p+f)%d
            else:
                for f in range(d*(p//d+1)-p,p,d):
                    assert (p*j+j+1)%f and (p*(j+1)+j)%f
                    count+=1
        print('independent progression terms after j=250',count)
