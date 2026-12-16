"""Can the next exceptional prime force a hit at its least two labels?"""
from math import prod
from closure_check import cert,ff,divs
from monotone_seed import check,info,step

def matched(p,r):
    a=next(d for d in range(3,4*r,4) if (p+d)%r==0)
    b=pow(a,-1,4*r)
    assert a%4==b%4==3 and (p*b+1)%(4*r)==0
    return a,b

def row(p,d,on_N):
    W=((p+d) if on_N else (p*d+1))//4
    sols=[h for h in divs(W*W) if (4*h+1)%d==0]
    print('N' if on_N else 'M',d,ff(W),len(sols),'hits')
    return sols

if __name__=='__main__':
    p=26483914848147316561
    cert(p)
    assert p%24==1 and p%prod([2,3,5,7,11,13,17,19,23,29,31])==1
    assert p%1369==2 and p%41==13
    assert next(a for a in range(2,38) if pow(a,p//2,p)==p-1)==37
    assert pow(41,p//2,p)==p-1
    assert matched(p,37)==(35,55) and matched(p,41)==(151,63)
    for d in [35,55,151,63]:
        assert not row(p,d,d in [35,151])
    # Misses at both matched positions for 41 remain misses after reversing.
    assert not row(p,151,False) and not row(p,63,True)
    assert not row(p,55,True)
    assert 8181 in row(p,35,False)
    f,q=(4*8181+1)//35,35
    assert 41 not in ff(8181)
    for r in sorted(set(ff(8181))):
        start=f+4*r,q+4*r
        if info(p,*start)[3]:
            assert step(p,start,r,1)==(f,q)
            print('positive control',start,r,(f,q),check(p,f,q))
            break
    else:raise AssertionError('no nonsolved predecessor')

def both(p,labels):
    cert(p)
    assert p%(24*5*7*11*13*17*19*23*29*31)==1 and p%1369==2
    assert all(pow(t,p//2,p)==p-1 for t in (37,41))
    assert labels==sorted({*matched(p,37),*matched(p,41)})
    print('all matched labels',p,labels)
    for d in labels:
        for on_N in [True,False]:
            W=((p+d) if on_N else (p*d+1))//4
            S={1}
            for t in ff(W):
                S={x*pow(t,i,d)%d for x in S for i in (-1,0,1)}
            assert (-(p if on_N else 1))%d not in S
            assert not row(p,d,on_N)
    return True

if __name__=='__main__':
    assert both(827438495231325978001,[35,55,75])
    p=50402347886822999427361
    assert both(p,[35,55,135,147])
    assert p%41==17 and all(p%d==1 for d in [35,55,135,147])
    assert 13523 in row(p,3,False)
    f,q=(4*13523+1)//3,3
    start=f+4*13523,q+4*13523
    assert info(p,*start)[3] and step(p,start,13523,1)==(f,q)
    print('different row, actual start, r, hit, denominators',start,13523,(f,q),check(p,f,q))
    # Regression: when d is not squarefree, p=1 at the primes need not give p=1 mod d.
    p=29126937481067240614801
    cert(p)
    d=147
    assert p%7==1 and p%d==43
    S={1}
    for t in ff((p+d)//4):
        S={x*pow(t,i,d)%d for x in S for i in (-1,0,1)}
    assert (-p)%d in S and d-1 not in S
    h,=row(p,d,True)
    print('N target correction',p,d,(-p)%d,h,check(p,d,(4*h+1)//d))
