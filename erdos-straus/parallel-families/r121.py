"""Replay the class 121 refinement. Run with assertions enabled and Python >=3.9."""
from fractions import Fraction
from math import lcm, prod
from pathlib import Path
import json

rules = [(5544,383,14591),(5016,27311,335),(594,383,335),
         (151470,171719,3239),(188100,1439,8940959),(1078,999,423),
         (3234,383,1655),(121,75,71),(5082,383,3503),(242,31,687),
         (59774,911,2887)]
L = 6*840*11*13*17*19
period = lcm(L,*(4*n for n,d,Q in rules))
reps = period//L
data = json.loads((Path(__file__).resolve().parents[1]/'research-2026-12-15'/'six_progress.json').read_text())
base = [b for b in data['base']['121'] if b%11==2]
assert len(base)==11
for n,d,Q in rules:
    assert d%4==Q%4==3 and 4*n*n%(d*Q-1)==0
    print(n,d,Q,(d*Q-1)//4,(-d)%(4*n),4*n)

def weight(p):
    return prod(len(set.intersection(*(set(data['mixed'][str(q)][str(t)]['121'][str(p%t)])
                                      for t in (11,13,17,19)))) for q in (23,31,47,59))

def wins(p):
    return [(d,Q) for n,d,Q in rules if (p+d)%(4*n)==0]

closed = []
total = covered = 0
used = set()
for b in base:
    lift = [wins(p) for p in range(b,period,L)]
    count = sum(map(bool,lift))
    used.update(row[0] for row in lift if row)
    assert 0<count<=reps
    if count == reps:
        closed.append(b)
    total += reps*weight(b)
    covered += count*weight(b)
    print('base',b,'covered',count,'of',reps,'weight',weight(b))
assert len(used)==len(rules) and closed == [175944001]
print('weighted covered',covered,'of',total,'remaining',total-covered,'period',period)
p=112819610511841
assert p%L in base and (383,14591) in wins(p)
N,M,H=(p+383)//4,(p*14591+1)//4,(383*14591-1)//4
assert N*N%H==0
den=(N,N*M//H,p*M)
assert sum(Fraction(1,d) for d in den)==Fraction(4,p)
print('denominators',den)

# For W=N/2772 and x|W, try all H=h*x^i*(W/x)^j with h|2772².
q,g=383,2772
T={-pow(4*h,-1,q)%q for h in range(1,g*g+1) if g*g%h==0}
assert len(T)==177
X={x for x in range(1,q) if x not in T and x*x%q not in T}
assert len(X)==134
small=[]
for w in X:
    allowed={x for x in X if (y:=w*pow(x,-1,q)%q) in X
             and x*w%q not in T and y*w%q not in T}
    if allowed=={1,w} and w not in (1,q-1): small.append((w,4*g*w%q))
assert sorted(small)==[(82,357),(159,43),(169,236),(272,194)]
print('two residues',sorted(small))

assert L%210672==0 and 175944001%210672==32881
assert 421344%22176==421344%20064==0
assert (27311,335) in wins(32881) and (383,14591) in wins(243553)
assert covered==2262200640 and total==3158001000

# Check added coverage against the original catalogue and all its extra tests.
import os, sys
src = Path(__file__).resolve().parents[1]/"research-2026-12-15"
os.chdir(src)
sys.path.insert(0,str(src))
from six_certificate import solve
assert solve(p) is None
