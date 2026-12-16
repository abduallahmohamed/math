"""Local certificates against finite families of single-prime refinements."""
from representative13 import rows,ff,gcd,Path,TemporaryDirectory,run
from shared13 import reach
from anchor25 import M,starts
from math import prod,lcm
from sympy.ntheory.modular import crt
S=set(ff(M))
J=M//52

def forms(x):
    return [v//4 for q in range(3,20,4) for v in (x+q,x*q+1)]

def early(x):
    H=[]
    for j,n in enumerate(forms(x)):
        q=3+4*(j//2)
        f=[l for l in ff(n) if l in S]
        h=prod(f)
        co=n//h
        assert gcd(co,M)==1
        R=reach(q,f+[co%q])
        if q-1 in R or (j%2==0 and -x%q in R):return None
        H.append(h)
    return H

def demo(b,base,menu,blocked):
    # Realize one avoidance progression per class. Include all outside primes
    # encountered as obstructions at the first representative, and 17.
    j,H=base
    period=M
    for A,d in menu:period=lcm(period,52*A)
    for h in H:period=lcm(period,4*h*prod(S))
    for r in blocked[0]|{17}:period=lcm(period,r)
    from collections import Counter
    powers=Counter()  # periods are assembled from known factors
    for n in [M]+[52*A for A,d in menu]+[4*h*prod(S) for h in H]+list(blocked[0])+[17]:
        powers |= Counter(ff(n))
    mods=[]; residues=[]
    for r,e in sorted(powers.items()):
        i=j if r in S else next(k for k,obs in enumerate(blocked) if r not in obs)
        mods.append(r**e)
        residues.append(b+i*M)
    y,step=map(int,crt(mods,residues))
    assert step==period and gcd(y,period)==1 and y%M==b
    assert menu and all((y+d)%(52*A) and period%(52*A)==0 for A,d in menu)
    for k,(h,n) in enumerate(zip(H,forms(y))):
        q=3+4*(k//2)
        co,rem=divmod(n,h)
        assert not rem and gcd(co,period)==1 and period%(4*h*prod(S))==0
        R=reach(q,ff(h)+[co%q])
        assert q-1 not in R and (k%2 or -y%q not in R)
    print('example',b,'pairs avoided',len(menu),'residue',y,'step',period)

def local(exe,b):
    menu=set()
    blocked=[]
    common=None
    base=None
    counts=[]
    for j in range(10):
        x=b+j*M
        assert gcd(x,M)==1 and x<2**32
        data=list(rows(exe,x))
        excess={A//gcd(A,J) for row in data for A in row[:2]}
        assert 1 not in excess
        for a,big,c,d,q in data:
            for A in (a,big):
                D=52*A*c-x
                assert D*q==52*A*A+1 and (x+D)%(52*A)==0
                if len(set(ff(A//gcd(A,J))))==1:menu.add((A,D))
        bad=set()
        for e in excess:
            support=set(ff(e))
            if len(support)==1:bad.update(support)
        if base is None and bad.isdisjoint(S):
            H=early(x)
            if H:base=(j,H)
        outside=(bad|set(ff(x))|{l for n in forms(x) for l in ff(n)})-S
        blocked.append(outside)
        common=outside if common is None else common&outside
        counts.append((len(data),len(common)))
        if not common and base:break
    print('b',b,'small',base,'rows and remaining primes',counts,'left',sorted(common),flush=True)
    assert base and not common
    demo(b,base,menu,blocked)
    return True

def all_classes(exe):
    assert len(set(starts))==22 and M==52*J and S=={2,3,5,7,11,13,19}
    res=[local(exe,b) for b in starts]
    print('complete',sum(res))
    assert all(res)

if __name__=='__main__':
    with TemporaryDirectory() as wd:
        exe=str(Path(wd)/'factors')
        run(['cc','-O3','-std=c11','axis_factors.c','-o',exe],check=True)
        all_classes(exe)
