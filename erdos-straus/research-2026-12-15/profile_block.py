"""Check finite hypotheses of the conditional obstruction, not primality of progressions."""
from joined_profiles import *
from itertools import combinations

def forms(a,T):
    data=[('p',a,T)]
    for q in range(3,32,4):
        data+=[('N'+str(q),(a+q)//4,T//4),('M'+str(q),(q*a+1)//4,q*T//4)]
    data+=[('plus',a+1,T),('add',a+2,T),('mul',2*a+1,2*T)]
    return data

def cert(a,T):
    out=[]
    for name,x,b in forms(a,T):
        h=gcd(x,b)
        y,z=x//h,b//h
        if gcd(y,T)!=1: return
        if name in ['plus','add','mul']:
            mod=4 if name=='plus' else 8
            if z%mod or any(u%mod==mod-1 for d in divs(h) for u in (d,d*y)):return
        elif name!='p':
            q=int(name[1:])
            if z%q or (-a if name[0]=='N' else -1)%q in reach(q,ff(h)+[y]):return
        else:
            if h!=1:return
        out.append((h,y,z))
    assert len(out)==20 and not any(y*u==z*v for (_,y,z),(_,v,u) in combinations(out,2))
    assert all(gcd(y,z)==1 for _,y,z in out)
    assert all(T%r==0 for r in [2,3,5,7,11,13,17,19])
    return out

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    m=48*step
    print('period',m)
    uncovered=set(base)
    for row in Path('joined_profiles.log').read_text().splitlines():
        if not row.startswith('residual '):continue
        p=int(row.split()[1])
        if p%S not in uncovered:continue
        for j in range(48):
            a=p+j*step
            c=cert(a,m)
            if not c or rules(a,m):continue
            print('parent',p%S,'representative',a,'h,y,z',c,flush=True)
            uncovered.remove(p%S)
            break
        if not uncovered:break
    print('uncovered',sorted(uncovered))
