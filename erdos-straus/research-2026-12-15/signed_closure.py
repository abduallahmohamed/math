"""Finite checks of sign reversal, divisor closure and subgroup enlargement."""
from collections import deque
from negative_closure import neighbors
from mutual_inverse import neg,lifted,verify
from closure_check import divs,cert

def enlarge(p,H,gens):
    H=set(H)
    for x in gens:
        if x in H:continue
        old=list(H)
        t=x
        while t not in H:
            H.update(t*y%p for y in old)
            t=t*x%p
    return H

def orbit_test(p):
    cert(p)
    N={m for m in range(1,p) if neg(p,m)}
    nu=min(N)
    H=enlarge(p,{1},[p-1,*range(2,nu)])
    report=[]
    while True:
        remaining=set(N)
        while remaining:
            M=min(remaining)
            remaining.difference_update(M*u%p for u in H)
        Y=(p-1)//M
        F=enlarge(p,H,(x for x in range(2,Y+1) if x not in N))
        report.append((len(H),M,Y,len(F)))
        assert not F&N and F>=H
        if F==H or 2*len(F)==p-1:break
        H=F
    # Independent check from the least nonsquare using only the two elementary moves.
    seen={nu}
    todo=deque([nu])
    while todo:
        u=todo.popleft()
        for v in [p-u,*divs(u)]:
            if v in N and v not in seen:
                seen.add(v)
                todo.append(v)
    assert {x*nu%p for x in F}<=seen<=N
    print('p, least nonsquare, (size,M,Y,next size), reached, total',p,nu,report,len(seen),len(N))
    return len(seen)==len(N)

def escape():
    p=34297
    assert p-262==34035 and 5 in divs(34035) and neg(p,5)
    assert lifted(p,5)
    for _,row in lifted(p,5):verify(p,row)
    print('escape by negation',p,[262,p-262,5],lifted(p,5))

if __name__=='__main__':
    escape()
    assert orbit_test(34297) and orbit_test(12457)
    assert not orbit_test(13) and not orbit_test(257)
