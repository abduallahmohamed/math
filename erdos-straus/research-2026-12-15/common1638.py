"""Compare axis tests with full H divisors and verify the mixed positive control."""
from common_prime import cert,divs,signed,ff
from monotone_seed import check,info

for p in (9886801,22859761,146823601,288084721,2839433521):
    cert(p)
    assert p%1441440==1238161
    k=(p+167)//6552
    assert p==6552*k-167 and pow(167,-1,6552)==5375
    B=5375*k-137
    rows=[[h for h in divs(1638*v*v) if (h-137)%d==0] for d,v in ((167,k),(5375,B))]
    for d,v,row in zip((167,5375),(k,B),rows):
        assert sorted(row)==sorted(h//1638 for h in divs((1638*v)**2) if h%1638==0 and (4*h+1)%d==0)
    print('p, number of hits on each axis',p,*map(len,rows))
    if p==146823601:
        assert not any(rows)
        print('unrestricted hit',check(p,11,511855))
    if p==288084721:
        assert (137+53*5375) in rows[1]
        print('single lift',check(p,347423,5375))
    if p==2839433521:
        assert not any(rows)
        for d in (63,167):
            for W in ((p+d)//4,(p*d+1)//4):
                assert all((4*h+1)%d for h in divs(W*W))
        assert 62 in signed(ff((p+63)//4),63)
        i,j=295,2
        f,Q=167+6552*i,5375+6552*j
        h=137+5375*i+f*j
        assert info(p,f,Q)[2]==1638*h and 1638*(k+i)**2%h==0
        print('two lifts',f,Q,check(p,f,Q))
