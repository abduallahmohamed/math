"""Targeted filter. A survivor must be rechecked by index_two.py."""
from index_two import *
from positive_return import parents as first
from subprocess import check_output
from sys import argv

def smaller(p):
    for b in range(1,100):
        for U in divs(p+b):
            if U==1 or (U-1)%b: continue
            r,s=(p+b)//U,(U-1)//b
            if r%4==s%4==2:h=1
            elif {r%8,s%8}=={3,5}:h=2
            else:continue
            n=(r*s-1)//h
            if n>max(r,s) and any((z+1)%b==0 for z in divs(U)):return True
    return False

def early(p):
    for n in range(3,15000,4):
        r=p%n
        for h in (1,2):
            s,e=divmod(h*n+1,r)
            if e or s>=n or pow(n,p//2,p)!=p-1:continue
            yield h,n,r,s

def miss(p,L):
    W={w for h,n,r,s in L for w in [n]+[A*C for A,C in (parents(n,r,s) if h==2 else first(r,s))]}
    for w in sorted(W):
        for A in divs(w):
            for d in divs(A*p+w//A):
                if (p+d)%(4*w)==0 or (d+1)%(4*w)==0:return False
    return True

def search(path,exe):
    for i,line in enumerate(open(path)):
        p=int(line)
        if smaller(p) or not miss(p,early(p)):continue
        print('candidate',i,p,flush=True)
        L=[tuple(map(int,x.split())) for x in check_output([exe,str(p)]).decode().splitlines()]
        if any(b<=s+2 and any((u+1)%b==0 for u in divs(b*s+1))
               for h,n,r,s in L for b in [p//n//h]):continue
        if miss(p,L):
            print('survivor',p)
            return
if __name__=='__main__': search(*argv[1:])
