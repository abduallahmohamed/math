"""Exact divisor closure of negative inverse labels. Stop on an exit or exhaustion."""
from collections import deque
from closure_check import cert,divs,witness
from mutual_inverse import inverse_data,edge,lifted,neg,verify
from dual_index import dual

def neighbors(p,u):
    a,b,c,K,J=inverse_data(p,u)
    return {d for t in (p+a,p*b+1) for d in divs(t) if 1<d<p and neg(p,d)}

def search(p,u):
    cert(p)
    assert p%24==1 and u%8==6
    a,b,c,K,J=inverse_data(p,u)
    assert c==2 and K%2==1
    path={u:(u,)}
    work=deque([u])
    while work:
        m=work.popleft()
        if edge(p,m) or lifted(p,m):
            for tag,row in lifted(p,m):verify(p,row)
            return path[m],path
        for v in sorted(neighbors(p,m)):
            if v not in path:
                path[v]=path[m]+(v,)
                work.append(v)
    return None,path

if __name__=='__main__':
    p=3457
    route,visited=search(p,94)
    assert dual(p,1563)==(18,1,9,2,94,2)
    assert route and len(route)==3
    assert 439 in neighbors(p,1739) and 1739 in neighbors(p,94)
    assert edge(p,439)==(8,55,8)
    verify(p,edge(p,439))
    print('escape',p,route,edge(p,route[-1]))
    p=34297
    route,visited=search(p,262)
    assert dual(p,7887)==(84,1,21,2,262,2)
    block={131,262,2749,4937,5498,19243}
    assert route is None and set(visited)==block
    for m in sorted(block):
        a,b,c,K,J=inverse_data(p,m)
        N=neighbors(p,m)
        assert N<=block and J in N and not edge(p,m) and not lifted(p,m)
        assert c>1 and K%c and (K+1)%a
        print(m,'alpha,beta,c,K,J',a,b,c,K,J,'neighbors',sorted(N))
    print('solution outside tested rule',witness(p,1,2,4*2*1715-1,1))
