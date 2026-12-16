"""Check the entire candidate list and the two false positives at modulus 143."""
from f3_powers import residue
from collections import Counter
from math import gcd
from sys import argv
from pathlib import Path
rows=[tuple(map(int,l.split())) for l in Path(argv[1]).read_text().splitlines()]
assert len(set(rows))==len(rows)==570
assert {(k,i) for k,i,*_ in rows}=={(k,i) for k in range(1,12,2) for i in range(k+1)}
seen=Counter()
passed=[]
checks=0
for k,i,side,x,D in rows:
 a,b=11**i,13**(k-i)
 R=a*b
 t=4*x*x*D
 d=4*x*D
 assert 0<2*x*D<R and side in (0,1)
 assert (t*(2 if side else 1)+(1 if side else 2))%a==0
 assert (t*(15 if side else 1)+(1 if side else 15))%b==0
 seen[k]+=1
 for z in range((-R)%d,R,d):
  checks+=1
  if (t+1)%z:continue
  s=(t+1)//z
  m=R*s
  assert (m+1)%d==0
  y=(m+1)//d
  B,C=(x,y) if not side else (y,x)
  assert B+C==((R+z)//d)*s
  passed.append((m,R,s,B,C,D))
  # Changing the exceptional part changes the prescribed residue.
  assert gcd(s,143)>1
  p=residue(m,2,15)
  assert (B+p*C)%m
  print('discard',m,'R',R,'s',s,'B,C,D',B,C,D,'true p residue',p,'nonzero remainder',(B+p*C)%m)
assert sorted(passed)==[(143,11,13,4,9,1),(143,13,11,9,2,2)]
assert checks==1249
print('candidate counts',sorted(seen.items()))
print('tested z',checks,'hits',0,'first possible modulus at least',11**13)
