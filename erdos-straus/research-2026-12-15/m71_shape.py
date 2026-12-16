"""Exact list calculation under a miss at M_71 with 12|M_71."""
from collections import Counter
from math import prod
q=71
def pos(x):return pow(x,35,q)==1
def extend(S,x):
 return S | {v*x%q for v in S} | {v*pow(x,-1,q)%q for v in S}
seed={1}
for x in [2,2,3]:seed=extend(seed,x)
forbidden={-x%q for x in seed}
assert len(seed)==13 and forbidden=={-pow(2,e,71)%71 for e in [*range(-2,3),*range(14,22)]}
target=pow(48,-1,q)
assert target==37==pow(2,15,q)
# The inverse-pair representatives are ordered with negatives first.
neg=[x for x in range(2,q) if not pos(x) and x not in forbidden and x<pow(x,-1,q)]
sq=[x for x in range(2,q) if pos(x) and x<pow(x,-1,q)]
alphabet=neg+sq
assert len(neg)==11 and len(sq)==17
# No allowed nonempty negative support can be stable under a nonidentity.
for r in neg:
 for s in [70,pow(2,5,q),pow(2,7,q)]:
    orbit={pow(s,i,q) for i in range(70)}
    assert (orbit | {r*x%q for x in orbit}) & forbidden
count,valid=Counter(),Counter()
best=[]
def walk(word,S,P,lo):
 if word:
    k=len(word)
    count[k]+=1
    if target in P:
        valid[k]+=1
        if not best or k>len(best[0]):best.clear()
        if not best or k==len(best[0]):best.append(word)
 for j in range(lo,len(alphabet) if word else len(neg)):
    x=alphabet[j]
    T=extend(S,x)
    if T & forbidden:continue
    assert len(T)>len(S)
    R={a*b%q for a in P for b in (x,pow(x,-1,q))}
    walk(word+(x,),T,R,j)
if __name__=='__main__':
 walk((),{1},{1},0)
 print('unoriented',dict(sorted(count.items())))
 print('valid',dict(sorted(valid.items())))
 print('max',best)
 assert best==[(52,)*20]
 assert [j for j in range(21) if pow(52,20-j,q)*pow(56,j,q)%q==target]==[5]
