"""Pointwise restrictions and sharp controls at D=13. Run with assertions."""
from class13 import S,M,J,early,forms,starts
from representative13 import factored,rows,gcd,ff,Path,TemporaryDirectory,run
from anchor25 import check,witness
from math import isqrt
from sympy import divisors

def projections(exe,w):
    # H=gcd(A,F), A=Hw. Smaller label L=4Hu-1.
    us=[u for u in range(1,isqrt(13*w*w//4)+2) if gcd(u,13*w)==1]
    nums=[13*w*w+4*u*u for u in us]
    for u,ds in zip(us,factored(exe,nums),strict=True):
        for L in ds:
            if L%52 not in (19,11) or (L+1)%(4*u):continue
            H=(L+1)//(4*u)
            A=w*H
            if L*L>52*A*A+1:continue
            Q,rem=divmod(52*A*A+1,L)
            if rem:continue
            d,Q=(L,Q) if L%52==19 else (Q,L)
            assert gcd(d+1,52*A)==gcd(Q+1,52*A)==4*H
            assert 44*H<=13*w*w+15
            if any((b+d)%gcd(52*A,M)==0 for b in starts):
                yield A,d,Q

def test(exe):
    assert len(starts)==22 and gcd(M,*[b-1 for b in starts])==1680
    assert 2*J==420*37620
    bad=divisors(37620)
    cache={w:sorted(projections(exe,w)) for w in sorted(set(bad)|set(range(1,14))|{25})}
    assert all(not cache[w] for w in bad)
    assert all(not cache[w] for w in range(1,13))
    assert cache[13]==[(13,799,11),(234,71,40103)]
    print('excluded w dividing 37620',len(bad),'values')
    print('first compatible w',13,cache[13])
    for p,A,d,w in [(38762157626641,234,71,13),(2424487959285841,4625,1505159,25)]:
        check(p)
        H=gcd(A,(p-1)//4)
        assert A==H*w
        Q,r=divmod(52*A*A+1,d)
        assert not r and (A,d,Q) in cache[w]
        assert (44*H==13*w*w+15)==(w==25)
        print('example',w,'H',H,witness(p,A,(p+d)//(52*A),d,2))
    # S-supported fixed pairs can be excluded at one common positive input per base.
    for b,i in zip(starts,[0,0,0,0,0,0,2,2,0,0,0,0,4,0,0,0,0,2,2,0,0,0],strict=True):
        x=b+i*M
        assert x<2**32 and early(x) and gcd(x,M)==1
        data=list(rows(exe,x))
        assert data and all(set(ff(A))-S for row in data for A in row[:2])
        print('S witness',b,x,len(data),early(x))
    assert all(set(ff((q+1)//4))<=S for q in range(3,20,4))

if __name__=='__main__':
    with TemporaryDirectory() as wd:
        exe=str(Path(wd)/'factors')
        run(['cc','-O3','-std=c11','axis_factors.c','-o',exe],check=True)
        test(exe)
