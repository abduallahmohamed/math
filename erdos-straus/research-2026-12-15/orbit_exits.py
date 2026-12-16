"""Two exact descriptions of inverse-label exits and the restricted orbit check."""
from closure_check import divs,cert,ff,witness
from mutual_inverse import neg,lifted,edge,inverse_data,cube,verify,primerange

def exits(p):
    out={d for d in divs(p+1) if 1<d<p and neg(p,d)}
    triples={T for _,_,_,T in cube(p)}
    for x,y,h in triples:
        verify(p,(x,y,h))
        for n,v in [(x,y),(y,x)]:
            out.update(u for u in divs(h*n-1) if max(h,n)<u<p and neg(p,u))
            if n<v<p and not neg(p,n):out.add(v)
    assert all(neg(p,u) and (edge(p,u) or lifted(p,u)) for u in out)
    return triples,out

def example():
    p=7082209
    cert(p)
    nu=next(x for x in range(2,p) if neg(p,x))
    size=21078
    assert nu==11 and set(ff(size))=={2,3,1171}
    assert pow(3,size,p)==1 and all(pow(3,size//d,p)!=1 for d in ff(size))
    H={pow(3,i,p) for i in range(size)}
    assert {2,p-1}<=H and len(H)==size
    S={x*nu%p for x in H}
    assert len(S)==size and all(neg(p,u) for u in S)
    # Exhaustive label calculation versus the complete triple list.
    raw=[]
    low=p
    for u in sorted(S):
        a,b,c,K,J=inverse_data(p,u)
        low=min(low,c)
        if c==0 or K%c==0 or (K+1)%a==0:
            raw.append((u,a,b,c,K,J))
        assert edge(p,u) is None and not lifted(p,u)
    assert low==2 and inverse_data(p,22)[2]==2
    assert len(raw)==2
    print('orbit',p,nu,len(S),(p-1)//size,'min c',low,'raw candidates',raw)
    assert [v[0] for v in raw]==[237,1422] and neg(p,62) and neg(p,293)
    T,E=exits(p)
    assert not E&S
    accessible={u for u in E if any(m in S for m in range(u,p,u))}
    assert p-nu in S and (p-nu)%31==0 and 31 in accessible
    print('triples, exit labels, accessible after taking a divisor',len(T),len(E),len(accessible))
    print('divisor path',nu,p-nu,31,lifted(p,31))
    assert (20,31,11423) in T
    print('F1',witness(p,1,11423,4*11423*5-1,1))

def first(p):
    cert(p)
    nu=next(m for m in range(2,p) if neg(p,m))
    for m in range(1,nu):
        W=(p+m,p*m+1)
        if any(neg(p,q) for w in W for q in ff(w)):
            return m,W
    raise AssertionError

def early():
    p=164089
    m,W=first(p)
    assert m==5
    assert not any(neg(p,d) and d%5==4 for w in W for d in divs(w))
    assert all(q%5==1 for q in ff(W[1]//6))
    assert neg(p,11) and inverse_data(p,22)[2]==2
    print('first nonsquare prime shift',p,m,[ff(w) for w in W],'defect two',inverse_data(p,22))

def controls():
    count=0
    for p in primerange(73,1800):
        if p%24!=1:continue
        cert(p)
        T,E=exits(p)
        direct={u for u in range(2,p) if neg(p,u) and (edge(p,u) or lifted(p,u))}
        assert E==direct
        if p==241:assert (1,11,23) in T and 252 not in E
        m,W=first(p)
        assert m==min(min(inverse_data(p,u)[:2]) for u in range(2,p) if neg(p,u))
        for w in W:
            for d in divs(w):
                if not neg(p,d):continue
                assert m<d<p
                if m>1:assert inverse_data(p,d)[2]==(-pow(d,-1,m))%m
        count+=1
    print('complete comparisons',count)
if __name__=='__main__':
    controls()
    early()
    example()
