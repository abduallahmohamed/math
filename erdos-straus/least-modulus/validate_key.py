"""Checks on the all-recipes key (keyscan):
 1. every reported (key m, prime n): an identity of modulus m gives an EXACT triple for n (rational arithmetic);
 2. minimality: no smaller modulus has an entry that gives an exact triple for n (direct try of every entry, not the table);
 3. negative control: a deliberately wrong residue must fail the exact check."""
import sys, random
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "research-2026-12-13"))
import families
from fractions import Fraction
def key_direct(n,mmax):
    for m in range(3,mmax+1):
        for r,f,par in families.entries(m):
            if f==0 or n%m!=r: continue
            try: return m,f,par,families.triple(n,f,par)
            except AssertionError: pass
    return None
rows=[l.split() for l in open(sys.argv[1]+'.blocks')]; rows=[(int(a),int(b)) for a,b in rows if int(a)>0]
random.seed(7); top=sorted(rows,reverse=True)[:40]; samp=random.sample(rows,min(160,len(rows)))
bad=0
for m,n in top+samp:
    k=key_direct(n,m)
    if k is None or k[0]!=m: bad+=1; print('MISMATCH',n,'scan',m,'direct',k and k[0])
    else:
        x,y,z=k[3]; assert Fraction(1,x)+Fraction(1,y)+Fraction(1,z)==Fraction(4,n)
print('checked',len(top+samp),'mismatches',bad)
# negative control
m,n=top[0]; k=key_direct(n,m); f,par=k[1],k[2]
try: families.triple(n+24,f,par); print('NEGATIVE CONTROL FAILED TO FAIL')
except AssertionError: print('negative control ok: same entry rejected for n+24')
print('record:',top[0],'family',f,'params',par)
