from research_paths import CLAUDE as src
from math import gcd
from pathlib import Path
import sys
from families import entries
for m in range(3,5001):
 for r in {r for r,f,a in entries(m) if f and gcd(m,r)==1 and (r-1)%gcd(24,m)==0}:
  print(m,r,1)
