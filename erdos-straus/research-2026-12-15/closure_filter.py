import sys
from sympy import factorint
def extra(x):
    p=480*x+1
    return [1+j*x for j in (96,384,300,420)]+[(p*(a*x+1)+1)//2 for a in (120,240,360)]
if __name__=='__main__':
    for line in sys.stdin:
        x=int(line)
        if all(all(q%4==1 for q in factorint(n)) for n in extra(x)):
            print('FOUND',x,480*x+1,flush=True);break
