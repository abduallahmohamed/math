from frontier import triple
from families import entries
from collections import Counter
from pathlib import Path

rows=Path('menu11.log').read_text().splitlines()
for p,row in zip((337,409,433),rows[:3]):
 counts=Counter()
 for m in range(3,301):
  for a,f,b in entries(m):
   if a==p%m:
    triple(p,f,b)
    counts[f]+=1
 assert list(map(int,row.split()[-7:]))==[counts[i] for i in range(1,8)]
 print(p,[counts[i] for i in range(1,8)])
assert rows[-1]=='profile 2 15 bound 1000003 family matches 0 0 0 0 0 0 0'
