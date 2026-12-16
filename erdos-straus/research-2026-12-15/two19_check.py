"""Replay fixed two-label obstructions with certified factors and exact fractions."""
from functools import lru_cache
from shared13 import ff
from parity_frontier import first_two
from retained_prime import divs,nu,cert,check

def neg(p,a):
    return pow(a,p//2,p)==p-1

@lru_cache(None)
def row(p,r):
    assert r<p and neg(p,r)
    cert(r)
    a=-p%(4*r)
    b=pow(a,-1,4*r)
    links,hits={},set()
    for side,q in [('N',a),('N',a+4*r),('M',b),('M',b+4*r)]:
        w=(p+q)//4 if side=='N' else (p*q+1)//4
        assert w%r==0
        for h in divs(w*w):
            t,rem=divmod(4*h+1,q)
            if rem:continue
            f,Q=(q,t) if side=='N' else (t,q)
            check(p,f,Q)
            hits.add((f,Q,h))
        links[side,q]={s for s in ff(w//r) if s!=r and neg(p,s)}
    return links,hits

def failed_tree(p,r,budget):
    visited=set()
    todo=[(r,budget)]
    while todo:
        x,k=todo.pop()
        if (x,k) in visited: continue
        visited.add((x,k))
        links,hits=row(p,x)
        assert not hits
        for y in set().union(*links.values()):
            if y<x or k:todo.append((y,k-int(y>x)))
    return sorted(visited)

def path(p,r,edges,hit):
    for q,y in edges:
        assert y in row(p,r)[0]['M',q]
        r=y
    assert hit in row(p,r)[1]
    print('rescued',p,edges,hit)

if __name__=='__main__':
    for p in (1726201,5929517521,3661462081,2521,67424628049):
        rec=first_two(p)
        _,f,r,u,c,out=rec
        print('prefix',nu(p),rec)
        assert all(miss for _,miss,_,_ in out)
        if p==1726201:
            assert all(small for *_,small in out)
        if p in (5929517521,3661462081):
            assert all(not small for *_,small in out)
        if p==5929517521:
            q=out[0][0]+8*r
            n=(p*q+1)//(4*r)
            assert n==4*1483*2472649 and neg(p,2472649)
            assert all((4*h+1)%q for h in divs((r*n)**2))
        if p==3661462081:check(p,15,6928542827)
        if p==2521:
            tree=failed_tree(p,r,0)
            assert tree==[(131,0),(191,0),(211,0)]
            print('no increases',tree)
            path(p,r,[(307,131),(831,1999),(8827,11)],(31,15,116))
        if p==67424628049:
            tree=failed_tree(p,r,1)
            print('one increase',tree)
            assert {x for x,k in tree}=={r,14194658537,13603214431,1097}
            path(p,r,[(11659898087,13603214431),(66072755811,16374552527),(574545703,41)],(35,567,4961))
