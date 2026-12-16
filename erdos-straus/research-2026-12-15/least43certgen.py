from least43joint import F
from sympy import factorint
from functools import lru_cache
@lru_cache(None)
def fac(n):
    if n<10000:return
    print('processing',n,flush=True)
    parts=factorint(n-1)
    with open('least43cert.txt','a') as out:
        print(n,*[int(p) for p,e in sorted(parts.items()) for _ in range(e)],file=out)
    for x in parts:fac(int(x))
for j,(x,y) in enumerate(F):
    fac((x+2332179*y)//(127 if j==4 else 1))
