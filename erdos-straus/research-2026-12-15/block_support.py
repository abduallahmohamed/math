"""Test the two-nonsquare condition on all square hits, with no threshold on g."""
from math import gcd,isqrt,prod
from sys import argv
from subprocess import check_output
from lift_gap import verify
from shared13 import ff
from d143 import ds
from reuse143 import five

def scan(p):
    five(p)
    s=isqrt(p)
    raw=check_output([argv[1]],input=f'{p} {s}\n',text=True)
    hits=[]
    pool=prod(((p+b)//4)*((p*b+1)//4) for b in range(3,20,4))
    for line in raw.splitlines():
        d,Q=map(int,line.split())
        g=gcd((p+d)//52,(p*Q+1)//52)
        A=(d*Q-1)//(52*g)
        assert max(d,Q)<=s and g%A==0
        verify(p,d,Q,A,g//A)
        negative=tuple(r for r in ff(g) if pow(r,(p-1)//2,p)==p-1)
        fresh=tuple(r for r in negative if pool%r)
        hits.append((d,Q,g,A,negative,fresh))
    assert hits and len(set(hits))==len(hits)
    return sorted(hits)

def independent(p):
    # Independently factor each u with prime certificates and enumerate divisors of u².
    s=isqrt(p)
    for d in range(19,s+1,52):
        u=(p+d)//52
        for h in ds(2*ff(u)):
            if 52*h+1<=s*d and (52*h+1)%d==0:
                yield d,(52*h+1)//d

if __name__=='__main__':
    for p in (169807029841,240410682961,430206048721,55829143082161):
        rows=scan(p)
        print('p, square hits, with two distinct negatives, with two fresh',p,len(rows),
              sum(len(set(z[-2]))>=2 for z in rows),sum(len(set(z[-1]))>=2 for z in rows))
        if p==430206048721:
            assert len(rows)==9 and all(len(z[-2])<=1 for z in rows)
            assert sorted(independent(p))==[z[:2] for z in rows]
            for z in rows: print('d Q g A negative',*z[:-1])
        if p==55829143082161:
            assert len(rows)==10 and all(len(ff(z[2]))>2 for z in rows)
            assert [z[-1] for z in rows if len(z[-1])>1]==[(2273,25373),(19,109)]
            for z in rows:
                if len(z[-1])>1: print('positive d Q g A negatives fresh',*z)
