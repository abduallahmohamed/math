#!/usr/bin/env python3
"""Resumable Erdős–Straus run: all n = 1 (mod 24) in [LO, HI], split into windows; one es_engine call per window.
Each finished window appends a line to run/log.jsonl and leaves run/w_<lo>.cert; re-running skips finished windows."""
import subprocess, json, os, sys, time
_p=lambda x:int(x) if x.isdigit() else int(float(x))      # exact for plain integers (float would round above 2^53)
LO,HI,THREADS=_p(sys.argv[1]),_p(sys.argv[2]),int(sys.argv[3]) if len(sys.argv)>3 else 8
import hashlib, struct
ENGINE_HASH=hashlib.sha256(open('es_engine.c','rb').read()).hexdigest()[:16]
G=struct.unpack('<Q',open('tables/R.bin','rb').read(8))[0]; W=8*(1<<24)*G      # G read from the table, not hard-coded                    # 8 blocks per window
done={}
if os.path.exists('run/log.jsonl'):
    for l in open('run/log.jsonl'):
        r=json.loads(l); done[(r['Nlo'],r['Nhi'])]=r
lo=LO
while lo<=HI:
    hi=min(HI,lo+W-1)
    if (lo,hi) not in done:
        r=json.loads(subprocess.run(['nice','-n','10','./es_engine',str(lo),str(hi),str(THREADS),f'run/w_{lo}'],capture_output=True,text=True,check=True).stdout)
        r['finished']=time.strftime('%Y-%m-%d %H:%M:%S'); r['engine_sha256']=ENGINE_HASH
        with open('run/log.jsonl','a') as f: f.write(json.dumps(r)+'\n')
        print(json.dumps(r),flush=True)
    lo=hi+1
print("DONE",LO,HI,flush=True)
