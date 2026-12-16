"""Can all inverse labels at the first nonsquare factor be stuck for one move?"""
from subprocess import check_output
from sys import argv
from negative_closure import neighbors
from mutual_inverse import lifted,inverse_data,neg,verify
from closure_check import ff,divs,witness
from inverse_lifts import recover
from orbit_exits import first

def audit(p):
    m,W=first(p)
    assert m==6
    nu=next(x for x in range(2,p) if neg(p,x))
    assert nu>8
    for k in range(1,9):
        for w in (p+k,p*k+1):
            primes=ff(w)
            if any(neg(p,x) for x in primes):
                assert k==6 and all(x%6==1 for x in primes)
            assert not any(neg(p,d) and (d+1)%k==0 for d in divs(w))
    initial={u for w in W for u in divs(w) if neg(p,u)}
    assert all(inverse_data(p,u)[2]==5 for u in initial)
    step=set().union(*(neighbors(p,u) for u in initial))
    low=min(inverse_data(p,u)[2] for u in step)
    hits=sorted(u for u in step if lifted(p,u))
    print('p,nu,initial,first neighborhood size,min defect,exit count',p,nu,sorted(initial),len(step),low,len(hits))
    return initial,step,low,hits

if __name__=='__main__':
    if len(argv)>1:
        candidates=list(map(int,check_output([argv[1]]).split()))
        assert candidates==[940921,1549321,10910881,13511521,32771281]
    assert audit(940921)[3]==[39]
    assert audit(10910881)[2:]==(3,[])
    p=13511521
    initial,step,low,hits=audit(p)
    assert initial=={19,711133} and len(step)==16 and low==5 and not hits
    nxt=set().union(*(neighbors(p,u) for u in step))
    assert len(nxt)==127
    route=[711133,92,428]
    for x,y in zip(route,route[1:]):assert y in neighbors(p,x)
    assert inverse_data(p,428)[2]==1
    assert ('lift',(11,31569,39)) in lifted(p,428)
    print('path, inverse data',[(u,inverse_data(p,u)) for u in route])
    print('F2',verify(p,(11,31569,39)))

    assert recover(p,92)==(39,5,1145542,29373,23)
    print('broader recovery already at one step',recover(p,92))
    p=32771281
    initial,step,low,hits=audit(p)
    assert initial=={757,43291} and low==5 and len(step)==15 and not hits
    assert all(recover(p,u) is None for u in step)
    for u in sorted(step):
        if u%4:continue
        a,b,c,K,J=inverse_data(p,u)
        assert all(t%b!=c and t%a!=c and (t+K)%a for t in divs(u//4))
        print('no reduced F1 or either F2 lift at',u)
    nxt=set().union(*(neighbors(p,u) for u in step))
    assert len(nxt)==93 and not any(lifted(p,u) for u in nxt)
    assert 8689 in neighbors(p,43291) and 92 in neighbors(p,8689)
    assert [u for u in sorted(nxt) if recover(p,u)]==[92]
    print('broader recovery at two steps',recover(p,92))
    for p,d,q in [(13511521,59,39),(32771281,39,59)]:
        A,D=5,23
        C=(p+d)//(4*A*D)
        assert p%120==1 and (p+d)%460==0 and d*q==4*A*A*D+1
        assert witness(p,A,C,d,2)[0]==(2,A,q*C-A,C,D,q)
        print('paired residue',p,p%23,d,q,witness(p,A,C,d,2)[1])
