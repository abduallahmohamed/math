from research_paths import CLAUDE as src
from collections import Counter
from pathlib import Path
for e in (8,10,11):
 rows=[tuple(map(int,s.split())) for s in open(str(10**e)+'.tsv')]
 hist=Counter()
 for a,z,n in rows: hist[z]+=n
 print(e,sum(hist.values()),max(hist))
 if e!=10:assert hist==dict(tuple(map(int,s.split())) for s in open(src/f'kscan_1e{e}.hist'))
 for K in (100,200,300,600,1000,1500,2000,2500,3000,4000,5000):
  x=sum(n for a,z,n in rows if a>K)
  y=sum(n for a,z,n in rows if z>K)
  print(K,x,x-y,y,round(100*(x-y)/x,3) if x else '-')
