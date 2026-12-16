"""Check exact minima and the input descent. Run at reduced priority with assertions on."""
from math import isqrt
from pathlib import Path
from subprocess import run,check_output
from tempfile import TemporaryDirectory
from sympy import sqrt_mod
from centered13 import check,center,divs,witness

P=1027937301543601
H=772751
LIM=7944527
BOX=3240778133041

def expected_counts(limit):
    # Number of local roots by prime powers and CRT, independent of sqrt_mod.
    composite=bytearray(limit+1)
    count=bytearray([1])*(limit+1)
    for r in range(2,limit+1):
        if composite[r]:continue
        if r*r<=limit:
            composite[r*r::r]=bytes([1])*((limit-r*r)//r+1)
        if r in (2,13):continue
        if pow(-52,(r-1)//2,r)!=1:
            count[r::r]=bytes(limit//r)
        else:
            for n in range(r,limit+1,r):count[n]*=2
    return count

def tables():
    assert isqrt(52*H*H+1)<=LIM
    n=expected_counts(LIM)
    fixed=[]
    roots=[]
    for side in (0,1):
        for L in range(11 if side else 19,LIM+1,52):
            if n[L]==0:continue
            rr=sorted({int(h) for h in sqrt_mod(-pow(52,-1,L),L,all_roots=True)})
            assert len(rr)==n[L],(L,rr,n[L])
            for h in rr:
                assert 0<h<L and (52*h*h+1)%L==0
                if 2*h>L:continue
                fixed.append((h,L,side))
                other=(52*h*h+1)//L
                if h<=H and other>L:
                    roots.append((h,other,L) if side else (h,L,other))
    roots.sort()
    assert len(set(roots))==len(roots)==54098 and len(fixed)==217091
    assert roots[-1]==(H,7944527,3908539)
    return fixed,roots

def execute(exe,p,mode,data):
    lines=''.join(' '.join(map(str,t))+'\n' for t in data)
    output=check_output([exe,str(p),str(mode)],input=lines,text=True)
    print(output.rstrip(),flush=True)
    return output.splitlines()

def swap(p,A,C,d,Q):
    assert 52*A*C==p+d and d*Q==52*A*A+1
    v=pow(p,-1,52*A)
    c=(v+Q)//(52*A)
    b=c*d-A
    assert v>0 and 52*A*c==v+Q and b==d-A%d and b>0
    assert 52*A*b==v*d+1
    return v,c,b

def descent(p,A,C,d,Q):
    initial=center(A,d,Q)
    sequence=[p]
    while True:
        B=C*Q-A
        assert 0<A<=B and 52*A*B==p*Q+1
        v,c,b=swap(p,A,C,d,Q)
        m=min(A,b)
        t=52*m*c-v
        r,u,z=swap(v,m,c,t,d)
        assert r==52*m*((d+52*m-1)//(52*m))-d and r<=p
        assert (r==p)==(C==1 and 2*A<min(d,Q))
        assert center(m,d,t)==initial
        if r==p:
            assert (A,d,Q)==initial and p==52*A-d
            return sequence
        p,C,Q=r,u,t
        A=min(m,z)
        d=52*A*C-p
        sequence.append(p)

def controls(exe):
    check(BOX)
    rows=execute(exe,BOX,2,[(27301319,)])
    assert rows[:-1]==['box 32299 27301319 1987']
    assert 52*32299*1929570==BOX+27301319
    print('minimum box row',witness(BOX,32299,1929570,27301319,2)[0])
    assert 27301319**2>225*BOX
    for p,A,C,d,Q in [(BOX,32299,1929570,27301319,1987),
                     (P,7171776,2756364,7944527,336657839),
                     (697478334001,1658703,9838,151074311927,947),
                     (2209982767441,7083278101,6,71,36746297043908741443)]:
        row,_=witness(p,A,C,d,2)
        assert row[-2:]==(13,Q)
        print('inverse descent',p,descent(p,A,C,d,Q))
    check(P)
    assert H**3>P and isqrt(P)==32061461 and LIM**2<P
    assert (LIM*5)**2>P
    print('large input solution',witness(P,7171776,2756364,7944527,2))

def depth_check():
    assert P//(26*25*49**4*(H+1))==0 and P//(26*25*49**3*(H+1))==17
    rows=[]
    for C in range(1,18):
        for d in divs(P*P+52*C*C):
            if d>P or (P+d)%(52*C):continue
            A=(P+d)//(52*C)
            Q,r=divmod(52*A*A+1,d)
            if r or A>C*Q-A:continue
            witness(P,A,C,d,2)
            h=min(A%d,(-A)%d)
            assert center(A,d,Q)==(h,d,(52*h*h+1)//d)
            rows.append((C,d,h))
    assert len(rows)==3 and all(C==4 for C,d,h in rows)
    print('all rows at C through 17',rows)

def input_bounds(roots):
    # Three competing successors of the minimum input in the same component.
    outcomes=[0,0,0]
    for h,d,q in roots:
        p0=52*h-d
        assert p0%52==33 and p0//25<d<p0 and (p0*p0+52)%d==0
        a=d-h
        b=q-h
        moves=[(104*h-d,h,2,d,q),(51*d-52*h,a,1,d,(52*a*a+1)//d),
               (52*q-d,b,2,(52*b*b+1)//q,q)]
        for p,A,C,D,Q in moves:
            assert p>p0 and A<=C*Q-A and p+D==52*A*C and D*Q==52*A*A+1
            assert center(A,D,Q)==(h,d,q)
            assert descent(p,A,C,D,Q)[-1]==p0
        assert moves[2][0]>moves[0][0]
        assert min(moves[1][0],moves[2][0])<650*h
        outcomes[(moves[1][0]>moves[0][0])-(moves[1][0]<moves[0][0])+1]+=1
    assert outcomes[0] and outcomes[2]
    print('first d lift vs second root input (below, equal, above)',outcomes)

def main():
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'scan')
        run(['cc','-std=c11','-O3','column_scan.c','-o',exe],check=True)
        controls(exe)
        depth_check()
        fixed,roots=tables()
        input_bounds(roots)
        assert execute(exe,P,1,fixed)==['hit 772751 7171776 2756364 7944527 7944527 0',
            'inputs 217091 labels 217091 hits 1','217091']
        small=execute(exe,P,0,roots[:410])
        assert roots[409][0]<=isqrt(isqrt(P))<roots[410][0]
        assert small[0]=='inputs 410 labels 122944997 hits 0'
        rest=execute(exe,P,0,roots[410:])
        assert rest==['hit 772751 7171776 2756364 7944527 7944527 0',
                      'hit 772751 7171776 2756364 7944527 336657839 1',
                      'inputs 53688 labels 721405466 hits 2',
                      '107376 220762445 332812786 147860620 19393344 468635 260']
        print('minimum reduced height',H,'minimum label',LIM)
if __name__=='__main__':
    main()
