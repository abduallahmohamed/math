"""Does missing both sides at 3 and 7 rescue the consecutive test?"""
from consecutive_gap import *
from shared_profiles import direct
from tempfile import TemporaryDirectory
from subprocess import check_output
def tail(p,start):
    with TemporaryDirectory() as wd:
        exe=wd+'/tail'
        check_output(['cc','-Wno-nullability-completeness','-O3','-std=c11','consecutive_tail.c','-o',exe])
        return check_output([exe,str(p),str(start)],text=True).split()


def audit(p):
    cert(p)
    assert p%S in base and all(list(direct(p,q))==[None,None] for q in (3,7))
    assert all(r==2 or r%4==1 for r in ff(p+1))
    assert all(r%8 in [1,3] for k in (p+2,2*p+1) for r in ff(k))
    for j in range(1,2501):
        d=4*j*(j+1)
        for b,k in [(j,j+1),(j+1,j)]:
            fs=divs(p*b+k)
            for f in fs:
                if f>=p or (p+f)%d or (p*b+k)%f:continue
                s=(p+f)//d
                Q,r=divmod(4*s*b*b+1,f)
                assert not r
                check(p,f,Q)
                return b,k,s,f,Q

    result=tail(p,2501)
    print('tail',p,result,flush=True)
    assert result[0]=='empty'

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    assert tail(56561137921,6)[0]=='hit' and tail(2132458561,251)==['empty','2109996']
    for p in [56561137921,2394610786801]:
        found=audit(p)
        print('p,b k s f Q',p,found,flush=True)
        if not found:
            h=next(direct(p,11))
            Q=(4*h+1)//11
            print('working',11,Q,check(p,11,Q))
            break
