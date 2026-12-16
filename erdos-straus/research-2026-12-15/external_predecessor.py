"""Finite part of the nonsquare immediate-predecessor lemma.
All arithmetic exact. No assumption that an exit exists for every prime.
"""
from math import gcd
from closure_check import cert,divs,ff
from monotone_seed import check,step,targets

def prime(n):
    return n>=2 and ff(n)==[n]

def small():
    rows=[]
    exceptions=[]
    for k in range(1,9):
        for v in divs(k*k):
            for Q in range(3,10*v//k+1,4):
                if Q<=v or 3*Q*k>=27*v+k:continue
                u=Q*k-v
                assert k*u%v==0
                J=k*u//v
                if J<=k:continue
                # t -> t+6Q changes f by 24v and p by 24u.
                classes=[t for t in range(1,6*Q+1,2)
                         if (4*t*v+1)%Q==0 and (4*t*k-(4*t*v+1)//Q)%24==1]
                if not classes:continue
                j=J-1
                assert j>k
                h=Q*j-u
                z=h//gcd(h,j*j)
                assert h>0 and z>1
                bound=max(Q,j*j//(j-k))
                rows.append((k,v,Q,J,z,bound))
                # For t>bound a new Q must be Q+4tw, w>=0. If w=0,
                # h|tj² forces t=z. Otherwise H=t(h+wd) divides t²j².
                # Since h+wd>j², we have t|h+wd and hence t|hQ+w.
                candidates=set(range(5,bound+1))|{z}
                for w in range(1,(j*j-1)//(4*(j-k))+1):
                    candidates.update(ff(h*Q+w))
                for t in sorted(candidates):
                    if t<5 or not prime(t) or (4*t*v+1)%Q:continue
                    f=(4*t*v+1)//Q
                    p=4*t*k-f
                    if p%24!=1 or not f<p<8*f or not prime(p):continue
                    if pow(t,p//2,p)!=p-1:continue
                    d=4*t*j-p
                    assert f>0 and d>0 and f%4==3
                    assert (p+f)//4==t*k and (p*Q+1)//4==t*u
                    F=4*t*J-p
                    assert F==d+4*t
                    assert all((4*H+1)%d for H in divs((t*j)**2))
                    check(p,f,Q)
                    check(p,F,Q)
                    assert step(p,(F+4*t,Q+4*t),t,1)==(F,Q)
                    exceptions.append((p,t,f,Q,d))
    assert len(rows)==12
    print('k,v,Q,J,z,bound',rows)
    print('exceptional p,t,f,Q,d',exceptions)

def miss(p,d):
    return all((4*H+1)%d for H in divs(((p+d)//4)**2))

def controls():
    # Combined extra restriction d<p and a=1 fails.
    p=73
    labels=targets(p)
    assert len(labels)==8
    assert all(not 0<f-4*t<p or not miss(p,f-4*t)
               for f,Q in labels for t in ff((f*Q-1)//4))
    print('all orientations at 73',labels)
    # A verified missed predecessor, and actual legal start, not a move d -> f.
    for p,f,Q,t in [(73,367,3,11),(193,39,3,29),(13613298169,55,3,41)]:
        cert(p);cert(t)
        if f<4*t:
            first=check(p,f,Q)
            f=4*first[1]-p
        d=f-4*t
        assert d>0 and pow(t,p//2,p)==p-1
        assert miss(p,d)
        assert step(p,(f+4*t,Q+4*t),t,1)==(f,Q)
        print('p,t,miss,hit,Q',p,t,d,f,Q)
    # Positive and negative controls for the complete row test.
    assert miss(73,19) and not miss(73,7)
    # Two consecutive dyadic labels above p cannot both hit.
    for p,t in [(433,29),(73,5),(97,5),(193,29),(241,7),(13613298169,37)]:
        if pow(t,p//2,p)!=p-1:continue
        j=1
        while 2*t*j<=p:j*=2
        flags=[miss(p,4*t*m-p) for m in (j,2*j)]
        assert any(flags)
        if p==433:assert flags==[False,True]
        print('dyadic p,t,j,miss flags',p,t,j,flags)

if __name__=='__main__':
    small()
    controls()
