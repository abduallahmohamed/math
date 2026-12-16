"""Check the shared path and successful exits without selecting an exit in advance."""
from monotone_seed import cert, check, divs, ff, info, step, targets


def path(p):
    cert(p)
    assert p % 24 == 1
    # Least integer strictly greater than F(3).
    v = ((p+3)**2+4)//12-2
    states = []
    for x in range(7, 3*p-3, 8):
        n = (p+x)//4
        odd = n//(n & -n)
        period = 8*odd
        v += (p-pow(p,-1,period)-v) % period
        state = x, x+v
        _, m, h, e, g = info(p, *state)
        assert m % odd == g % 2 == 0 and h > e == n*n
        if states:
            old = states[-1]
            t = (state[1]-old[1])//8
            assert 1 <= t <= (p-1)//2 and step(p,state,2,t) == old
        states.append(state)
    assert states[-1][0] == 3*p-4
    return states[::-1]


def exits(p, states):
    found = set()
    for index, (x,y) in enumerate(states):
        n = (p+x)//4
        for r in sorted(set(ff(n))-{2}):
            for b in (1,2):
                d = x-4*r*b
                if not 0 < d < p:
                    continue
                prev = (x,y) if b == 1 else step(p,(x,y),r,1)
                assert info(p,*prev)[3] == ((p+prev[0])//4)**2
                for h in divs(((p+d)//4)**2):
                    q, rem = divmod(4*h+1,d)
                    if rem or h%r:
                        continue
                    t, rem = divmod(prev[1]-q,4*r)
                    assert t>0 and rem==0 and step(p,prev,r,t)==(d,q)
                    den = check(p,d,q)
                    if not found:
                        print('first exit after',index,'grid moves', (x,y), 'r,b,t',r,b,t,'target',d,q,den)
                    found.add((d,q))
    return found


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for p in (73,97,241,3049):
        states=path(p)
        print('p',p,'start',states[0],'states',len(states))
        found=exits(p,states)
        assert found == {(d,q) for d,q in targets(p) if d<p}
        print('all small-orientation hits reachable',len(found))
