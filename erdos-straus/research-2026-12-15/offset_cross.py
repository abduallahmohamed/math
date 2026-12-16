from offset_cert import *
from tempfile import TemporaryDirectory
from subprocess import check_output
from shared_profiles import direct

def cross(p,d,bound):
    for j in range(1,bound):
        if gcd(j,d)>1:continue
        for b,k in ((j,j+d),(j+d,j)):
            for f in divs(p*b+k):
                if f<p and (p+f)%(4*b*k)==0:return b,k,f
    return check_output([exe,str(p),str(d),str(bound)],text=True).strip()

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    with TemporaryDirectory() as wd:
        exe=wd+'/cross'
        check_output(['cc','-Wno-nullability-completeness','-O3','-std=c11','offset_cross.c','-o',exe])
        assert cross(2132458561,2,1).startswith('hit')
        assert cross(1201,1,1).startswith('empty')
        p=5180558176081
        cert(p);cert((p+1)//2)
        assert list(direct(p,3))==[None,None]
        for d in (1,2):
            r=cross(p,d,1800)
            print(p,d,r,flush=True)
            assert r.startswith('empty')
