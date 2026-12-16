from sum_profile import *
from math import lcm
def choose():
    allow=start(a0);x,m=lift(a0,allow,None)
    pinned=lcm(m,*[4*b*k*part(x*b+k,m) for b,k in pairs])
    changes={}
    for it in range(12):
        bad=misses(x,m)
        print('step',it,len(bad),bad[:6],flush=True)
        if not bad:
            Path('sum_seed.txt').write_text(str(x)+'\n')
            print('solved',changes)
            return
        alter={l for b,k,h in bad for l in ff(h) if T%l}
        if not alter:break
        for r,options in allow:
            if r not in alter:continue
            M=pinned
            while M%r==0:M//=r
            best=None
            for n in options:
                y=x+M*((a0+n*T-x)*pow(M,-1,r)%r)
                if y==x:continue
                # Prefer avoiding already bad pairs, then avoid small products.
                if any((y*b+k)%r==0 for b,k,h in bad):continue
                score=sum(1/(b*k) for b,k in pairs if (y*b+k)%r==0)
                if best is None or score<best[0]:best=score,n,y
                if not score:break
            if best:
                _,n,x=best
                changes[r]=n
        pinned=lcm(pinned,*[4*b*k*part(x*b+k,m) for b,k in pairs])
if __name__=='__main__':choose()
