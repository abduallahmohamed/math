"""Exact stopping test for the forced squarefree part."""
from signed_arc43 import cert,check,step,info,P,a
from sympy import primerange

def count(p):
    assert p%1032==865
    hi = (2*p-1)//172
    cases=0
    found=[]
    for t in range(1,hi+1):
        v=172*t*t+1
        for st in range((p//(172*t)+1)*t,hi+1,t):
            cases+=1
            f=172*st-p
            if v%f==0:
                q=v//f
                check(p,f,q)
                found.append((f,q,t,st//t))
    return hi-p//172,cases,found

if __name__=='__main__':
    p=8254801
    cert(p)
    assert p%97==4 and p%P!=a and p%172==5 and p%24==1
    assert all(pow(r,(p-1)//2,p)==1 for r in primerange(2,43))
    assert pow(43,(p-1)//2,p)==p-1
    assert count(p)==(47993,591260,[])
    assert count(4993)[2]==[(167,103,10,3)]
    assert info(p,15,143)[3]==96 and step(p,(15,143),2,1)==(7,135)
    assert info(p,7,135)[2:4]==(4*59,0)
    print('least nonsquare 43',p,count(p),'positive control',count(4993))
    print('unrestricted hit',check(p,7,135))
