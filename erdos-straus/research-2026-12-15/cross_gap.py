from six_sieve import formulas
from math import gcd
from refine_gap import rules
from collections import Counter
def run(E,base,mods):
    step=E*mods
    L=[a+j*E for a in base for j in range(mods) if gcd(a+j*E,step)==1]
    missing=set(L)
    tab={}
    for h,r,label in formulas(step,step):
        if not label[0].startswith('F2') or gcd(r,h)>1:continue
        if h not in tab:tab[h]=set()
        tab[h].add(r)
    for h,x in tab.items():
        missing={a for a in missing if a%h not in x}
    print('modulus',step,'row count',len(L),'remaining',len(missing),flush=True)
    print('remaining by parent',Counter(a%E for a in missing),flush=True)
    print('possible (7,13,17)',sorted({(a%7,a%13,a%17) for a in missing})[:8],flush=True)
    return sorted(missing)
if __name__=='__main__':
    L=720*7*11*23
    D=run(L,[a for a in range(93601,L,720*11*23) if a%7 in (1,2)],13*17)
    assert all(not rules(p,L*13*17) for p in D[:5])
    S=L*13*17
    print('survivors',D,flush=True)
    assert len(D)==4
    from refine_gap import residual
    from sympy.ntheory.modular import crt
    both=[]
    for a in D:
        for k,P in residual():
            b=crt([S,L*3*31],[a,P])
            if b is not None:
                v,m=map(int,b)
                if not rules(v,m):both.append(v)
    print('joint modulus',S*93,'remaining',len(both),both,flush=True)
    # Verify each of the 384 determinations by the independent ratio method.
    for a in (640081,457921):
        for j in range(13*17):
            p=a+j*L
            if gcd(p,S)!=1:continue
            assert (p in D)==(rules(p,S) is None)
    print('Independent classifications agree for all 384 progressions')
