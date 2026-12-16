"""Test f=d+4t on both missed labels. Allow even the small-t cases."""
from closure_check import divs,ff,cert
from monotone_seed import check,step

p=13613298169
cert(p)
cert((p-1)//24)
assert p%24==1 and p%37 in [2,5,13,15,17,19,20,23,24,29]
assert next(i for i in range(2,38) if pow(i,p//2,p)==p-1)==37
for d in [111,259]:
    N=(p+d)//4
    assert all((4*h+1)%d for h in divs(N*N))
    for t in divs(N):
        U=N//t
        f=d+4*t
        assert len(set(ff(t)))==len(ff(t))
        hits=set()
        for g in divs(t):
            for C in divs(g*(U+1)**2):
                if (4*t*t*C+g)%f:continue
                H=t*t*C//g
                Q=(4*H+1)//f
                hits.add(H)
                check(p,f,Q)
                r=min(ff(H))
                assert step(p,(f+4*r,Q+4*r),r,1)==(f,Q)
        assert hits=={H for H in divs((N+t)**2) if H%t==0 and (4*H+1)%f==0}
        print(d,t,f,len(hits),min(hits,default=None))
        if 4*t>d:assert not hits
        if d==111 and t==5:assert 25*162063075 in hits
print('unrestricted',check(p,55,3))
