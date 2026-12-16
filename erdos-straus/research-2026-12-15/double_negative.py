"""Conditional exits under simultaneous negative characters at 11 and 23."""
from math import gcd
from itertools import product
from prefix_exit import cert, check, divs, ff
from shared13 import reach


def verify_system(q):
    m=(q+1)//4
    bad=(2,6) if q==11 else (5,14)
    # For d, the target is -1/4. For Q, the signed target is -1.
    seed=reach(q,ff(m))
    assert {r for r in range(1,q) if pow(r,q//2,q)==q-1 and -pow(r,-1,q)%q not in seed}==set(bad)
    assert 4*m%q==1 and bad[0]*bad[1]%q==1
    # Exhaust all lengths by keeping the finite set of reachable support states.
    # Residues of identity factors can be dropped. Any representation with
    # target reached remains successful after extension.
    for first in (True,False):
        queue=[(1,frozenset([1]),())]
        visited=set()
        while queue:
            total,D,profile=queue.pop()
            key=(total,D,profile)
            if key in visited:continue
            visited.add(key)
            hit=any((-pow(x,-1,q))%q in seed for x in D)
            if hit:continue
            if 'other' in profile or len(profile)>=3:
                # The symbolic profile tracks whether a nonsquare has occurred.
                assert 'neg' not in profile and all(i not in bad for i in profile)
            for r in range(2,q):
                neg=pow(r,q//2,q)==q-1
                if r in bad and 'other' not in profile:
                    label=tuple(sorted(profile+(r,))) if len(profile)<2 else ('other','neg')
                else:
                    label=('other','neg') if neg or 'neg' in profile or any(i in bad for i in profile) else ('other',)
                S=frozenset(a*pow(r,e,q)%q for a in D for e in ([0,1,2] if first else [-1,0,1]))
                queue.append((total*r%q,S,label))
        # A residual pair of equal residues is possible for signed products
        # before enforcing total=1 on the M side.
        misses={profile for total,D,profile in visited if (first or total==1) and
                any(i in bad for i in profile) and
                not any((-pow(x,-1,q))%q in seed for x in D)}
        assert misses==({(bad[0],),(bad[1],),bad} if first else {bad})
        print('q',q,'side','N' if first else 'M','exceptional profiles',sorted(misses))


def at31():
    G={pow(2,i,31) for i in range(5)}
    assert G=={1,2,4,8,16}
    assert pow(11,3,31)==29 and pow(11,6,31) in G
    assert len({frozenset(11**j*g%31 for g in G) for j in range(6)})==6
    for first in (True,False):
        for n in range(3):
            for extras in product(range(1,6),repeat=n):
                vals=(1,)+extras
                S={sum(a*b for a,b in zip(es,vals))%6 for es in product(
                    ([0,1,2] if first else [-1,0,1]),repeat=len(vals))}
                if first or sum(vals)%6==0:
                    assert (3 not in S)==(extras in ((),(5,)))
                if not first and n==2:
                    # Before enforcing the total, three nontrivial occurrences
                    # already force 3, except two extra even-class factors
                    # which also force 3 through the initial 1.
                    assert 3 in S
    print('31 forced 11, possible extra nonzero classes on N: none or 5, on M: 5')


def controls():
    for p,m,case in ((1204561,77,10),(7580161,11,19)):
        cert(p)
        assert p%720==p%7==1 and p%11==6 and p%23 in (5,14) and p%27==case
        u,rem=divmod(p+27,4*m)
        assert not rem
        h=11*u*u if m==11 else 49*u
        Q,rem=divmod(4*h+1,27)
        assert not rem
        print('d=27',p,'Q',Q,'denominators',check(p,27,Q))
    p=7651603322501041
    assert p%720==1 and p%11==2 and p%23==5
    assert (p+31)%44==0 and pow(43475018877847,5,31)==1
    p=24552721
    assert p%720==1 and p%11==6 and p%23==14 and p%27==1
    assert (31*p+1)==176*4324627 and 11*4324627%31 in {1,2,4,8,16}


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    verify_system(11)
    verify_system(23)
    at31()
    controls()
