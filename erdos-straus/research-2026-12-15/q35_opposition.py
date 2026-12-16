"""Exact Q=35 classification. Test all abstract lists via finite closure."""
from collections import deque
from opposite_first import ff,cert,hit,divs,check

coords={z*pow(3,i,35)%35:(z==6,i) for z in (1,6) for i in range(-5,7)}
assert len(coords)==24

def expected(total,least,one):
    return least!=7 and not one and total-least>=4

def closure():
    # Sign parity is encoded in the product residue. Store reachable signed
    # products before adjoining the two distinguished 3s. Clip above 6+4.
    todo=deque([(1,frozenset({1}),0,7,True)])
    seen=set()
    eligible=0
    while todo:
        state=todo.popleft()
        if state in seen:continue
        seen.add(state)
        prod,S,T,m,one=state
        if prod==1:
            eligible+=1
            assert expected(T,m,one)==any(-pow(3,i,35)%35 in S for i in range(-2,3))
        for v,(neg,d) in coords.items():
            new=S|{x*t%35 for x in S for t in (v,pow(v,-1,35))}
            todo.append((prod*v%35,new,min(10,T+abs(d)),min(m,abs(d)) if neg else m,one and v%7==1))
    print('states and eligible states',len(seen),eligible)

def controls():
    for p in (2521,8713,9649,226016569,2415658249):
        cert(p)
        M=(35*p+1)//4
        assert M%9==0
        F=ff(M//9)
        E=[coords[x%35] for x in F]
        T=sum(abs(d) for z,d in E)
        m=min(abs(d) for z,d in E if z)
        one=all(x%7==1 for x in F)
        assert hit(M,35)==expected(T,m,one)
        print(p,F,E,T-m,one,hit(M,35))
        if p==226016569:assert all(not hit((p*q+1)//4,q) for q in range(3,36,4))
        if p==2415658249:
            b,B=113,114827
            s=M//(b*B)
            assert s==1629
            f=(4*s*b*b+1)//35
            print('exit',f,35,check(p,f,35))

if __name__=='__main__':
    closure()
    controls()

def single(prod,S,T,m,bad7,exception):
    # 31 and 33 are actual residues, not absolute values of exponents.
    assert prod==3
    return m!=7 and T-m>=5 and bad7>=2 and exception!=(31,31,33)

def extend(state,v):
    prod,S,T,m,bad7,exception=state
    neg,d=coords[v]
    reach=S|{x*t%35 for x in S for t in (v,pow(v,-1,35))}
    if v!=1:
        if exception is not None and v in (31,33) and len(exception)<3:
            exception=tuple(sorted((*exception,v)))
        else:exception=None
    return prod*v%35,reach,min(11,T+abs(d)),min(m,abs(d)) if neg else m,min(2,bad7+(v%7!=1)),exception

start=(1,frozenset({1}),0,7,0,())

def single_closure():
    todo=deque([start])
    seen=set()
    eligible=0
    while todo:
        state=todo.popleft()
        if state in seen:continue
        seen.add(state)
        if state[0]==3:
            eligible+=1
            assert single(*state)==any(-pow(3,i,35)%35 in state[1] for i in [-1,0,1]),state
        for v in coords:
            todo.append(extend(state,v))
    print('single 3 states, eligible states',len(seen),eligible)
    for p in (33937,85081,2521,9649,226016569,2415658249):
        cert(p)
        M=(35*p+1)//4
        state=start
        for x in ff(M//3):state=extend(state,x%35)
        assert single(*state)==hit(M,35)
        print('single 3 control',p,ff(M//3),state[2:],hit(M,35))

if __name__=='__main__':single_closure()

if __name__=='__main__':
    for p in (27420121,1433771161,55575034321):
        cert(p)
        for q in range(3,36,4):
            assert not hit((p*q+1)//4,q)
            assert all((4*h+1)%q for h in divs(((p+q)//4)**2))
        state=start
        F=ff((35*p+1)//12)
        for x in F:state=extend(state,x%35)
        assert not single(*state)
        print('mixed prefix survivor',p,F,state[2:])

if __name__=='__main__':
    from monotone_seed import targets
    assert {q for f,q in targets(73)}=={3,23}
    print('73 all Q',[3,23])
