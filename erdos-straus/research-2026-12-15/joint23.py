"""Cross-shift restrictions through 23 and local certificates. No primality conjecture used in tests."""
from contextlib import redirect_stdout
from collections import Counter
from io import StringIO
from itertools import combinations, product
from math import gcd, prod
from sympy import jacobi_symbol as chi, primerange, isprime
from sympy.ntheory.modular import crt
from nineteen import classify, finite, parts, factors, enumerate_hit

def forms(K):
    for q in range(3,K+1,4):
        h=(q+1)//4
        g=gcd(6,h)
        for side in 'NM':
            yield side+str(q),(6*(1 if side=='N' else q)//g,h//g,q,g)

D=dict(forms(23))
pairs={11:(2,6),23:(5,14)}
def possible(q,r):
    return q==19 or r%q in pairs.get(q,())

def determinants():
    keep=[]; neg=[]; pos=set()
    for (i,(a,b,q,_)),(j,(c,d,s,_)) in combinations(D.items(),2):
        for r in sorted(set(factors(abs(a*d-b*c)))):
            if a*c%r==0:continue
            t=-b*pow(a,-1,r)%r
            assert (c*t+d)%r==0
            if (1+24*t)%r==0:continue
            assert chi(r,q)==chi(r,s)!=0
            if chi(r,q)>0:
                pos.add(r);continue
            neg.append((i,j,r,t))
            if possible(q,r) and possible(s,r):keep.append(neg[-1])
    print('66 pairs, negative collisions before filters',len(neg),'survivors',keep)
    print('positive collision bases before filters',sorted(pos))
    assert keep==[('N11','M19',13,6),('M11','N19',13,10)]
    return keep

def records():
    keep=determinants()
    with redirect_stdout(StringIO()):tabs=finite()
    special=sorted((a,b) for J,a,b in tabs if J==1 and 13 in b)
    print('19 when 13 shared, square and nonsquare entries',special)
    assert len(special)==3
    masks=Counter();examples=[]
    with open('big.check') as fp:
        for line in fp:
            p=int(line.split()[0]);t=(p-1)//24
            assert p>23 and p==1+24*t and isprime(p)
            L={i:a*t+b for i,(a,b,q,g) in D.items()}
            mask=[]
            for i,(a,b,q,g) in D.items():
                f=6 if i[0]=='N' else 2
                cat=classify(p,q,f,tabs)
                assert cat!='forced'
                if cat=='pair':
                    mask.append(i)
                    if q==11:assert t%5==0 and t%3!=(1 if f==6 else 2)
                    if q==23:assert t%2==0 and t%3!=(2 if f==6 else 1)
            masks[tuple(mask)]+=1
            for i,j in combinations(L,2):
                d=gcd(L[i],L[j])
                for r in set(factors(d)):
                    if pow(r,(p-1)//2,p)==1:continue
                    assert (i,j,r,t%r) in keep and d==13 and L[i]%169 and i in mask
                    f=6 if j[0]=='N' else 2
                    a,b,_,J=parts(p,19,f)
                    pattern=tuple(sorted(x for x in a if x!=1)),tuple(sorted(b))
                    assert J==1 and pattern in special
                    assert all(not enumerate_hit(p,q,z) for q in range(3,24,4) for z in [2,6])
                    examples.append((p,i,j,pattern))
    print('observed pair patterns',sorted(masks.items()))
    print('observed negative shared factors',examples)
    assert sum(masks.values())==333 and len(examples)==4

def miss(q,entries):
    reach={1}
    for r in entries:
        reach={a*b%q for a in reach for b in (1,r,pow(r,-1,q))}
    return q-1 not in reach

def certificate(mask):
    # Give each M pair a private prime divisor. Residues are fixed for all t in a class.
    private={i:next(r for r in primerange(530,2000) if r%q==z)
             for i,q,z in [('M11',11,2),('M23',23,14)] if i in mask}
    assert len(set(private.values()))==len(private)
    fixed={4:0,3:0,25:0,7:0,13:0,17:0,19:0}
    for q,z in [(11,2),(23,5)]:
        fixed[q]=((z-1)*pow(24,-1,q))%q if 'N'+str(q) in mask else 0
    for i,r in private.items():
        a,b,_,_=D[i]
        fixed[r*r]=(r-b)*pow(a,-1,r*r)%(r*r)
    t,A=map(int,crt(list(fixed),list(fixed.values())))
    p=1+24*t
    assert gcd(p,A)==1
    neg=[]
    for i,(a,b,q,g) in D.items():
        h=(q+1)//4
        div=h*private.get(i,1)
        assert g*a*A%div==0 and g*(a*t+b)%div==0
        C=g*(a*t+b)//div
        assert gcd(C,A)==1 and (g*a*A//div)%prod(set(factors(A)))==0
        entries=list(factors(div))+[C%q]+([pow(p,-1,q)] if i[0]=='N' else [])
        assert miss(q,entries),(mask,i,entries)
        if any(chi(x,q)<0 for x in entries):
            neg.append(i)
            assert sorted(x%q for x in entries[len(factors(h)):] if x%q!=1)==list(pairs[q])
    assert set(neg)==set(mask)
    return t,A,private

if __name__=='__main__':
    records()
    for bits in product((0,1),repeat=4):
        mask=[i for i,x in zip(('N11','M11','N23','M23'),bits) if x]
        print('local mask',mask,'t, step, private',certificate(mask))
    assert not miss(11,[2,6,3,2]) and miss(11,[2,6,3])
