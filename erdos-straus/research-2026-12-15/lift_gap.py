from refine_gap import rules
from math import gcd
S=281801520
base=(143271361,159847921,179156881,200833921)
def test(D,S,r):
    out=[]
    for p in D:
        row=[]
        for j in range(r):
            v=p+S*j
            if gcd(v,S*r)>1:continue
            if not rules(v,S*r):row.append(v)
        out.extend(row)
        print(r,p,len(row),[x%r for x in row],flush=True)
    return out
if __name__=='__main__':
    for r in (19,29,37):
        A=test(base,S,r)
        print('total',r,len(A),flush=True)
