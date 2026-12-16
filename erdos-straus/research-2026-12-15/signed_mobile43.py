"""The cofactor restriction s | A+6 misses. Run with assertions enabled."""
from signed_arc43 import a, P, cert, ff, divisors, check, step, info
from math import prod
import json
from pathlib import Path
known = json.loads(Path(__file__).with_suffix(".json").read_text())
p = a+277*P
A,m = (p+167)//172,(103*p+1)//172
c,R = 38376,38420851728587969
assert A+6==c*R and R>4*c*c and R>1199 and A%6==0
for v in (p,A//6,R):
    cert(v)
ff(m)
assert all((4*h+1)%167 for h in divisors((43*A)**2))
assert all((4*h+1)%103 for h in divisors((43*m)**2))
assert all((172*t*t+1)%1199 for t in divisors(A+6))
print(p,'A+6',c,R,'candidate s',len(divisors(c)))
for s in divisors(c):
    v = p*p+172*s*s
    factors = known[str(s)]
    for r in factors:cert(r)
    ds = {1}
    for q in factors:
        ds |= {d*q for d in ds}
    assert prod(factors)==v
    assert all((p+f)%(172*s) for f in ds)
    print(s,factors,len(ds))
f,t,s = 2231,15056638149629,97926150
Q = (172*t*t+1)//f
assert f*Q==172*t*t+1 and p+f==172*s*t and (A+6)%s
assert info(p,f+172,Q+172)[3] and step(p,(f+172,Q+172),43,1)==(f,Q)
check(p,f,Q)
print('outside solution',f,Q,s,t)
for b in (4993,7057):
    cert(b)
    assert (b+167)%1032==0
    rows = [(d,t) for d in range(167,b,172) for t in divisors((b+d)//172)
            if (172*t*t+1)%d==0]
    print('broader progression',b,rows)
    assert rows==([(167,10)] if b==4993 else [])
check(7057,3,7)
