"""A least-label pair at the common divisor g. Negative and positive controls."""
from cofactor_route import targets,info,check,neg,cert

def defect(p,u):
    f=-p%(4*u)
    q=pow(f,-1,4*u)
    c=(f*q-1)//(4*u)
    assert 0<c<min(f,q) and 4*u*c+1==f*q
    return f,q,c

def test(p):
    cert(p)
    full=[(f,q) for f,q in targets(p) if f<p]
    direct=set()
    for u in range(1,p//2+1):
        f,q,c=defect(p,u)
        if u%c==0 and f<p:
            check(p,f,q)
            assert neg(p,u//c)
            direct.add((f,q))
    captured=set()
    for f,q in full:
        n,m,h,e,g=info(p,f,q)
        a,b,c=defect(p,g)
        assert min(f,q)<2*g
        r=h//g
        assert g%r==0 and (r-c)%min(f,q)==0
        if r<min(f,q):
            assert (a,b,c)==(f,q,r)
            captured.add((f,q))
    assert captured==direct
    print(p,len(full),len(direct),min(full),min(direct))
    if p==16921:
        assert [(q,info(p,f,q)[2]//info(p,f,q)[4]) for f,q in full if f==11]==[(78503,51),(383279,249)]
        assert min(direct)==(15,31) and defect(p,58)==(15,31,2)
        print('least pair at 4233',defect(p,4233))

if __name__=='__main__':
    for p in (73,97,241,1033,1201,2521,3049,16921):test(p)
