"""Each row gives case, prime (0 on exhaustion), search index, survivors tested, variant."""
import subprocess
for mode in range(7):
    for mask in range(16):
        if mode and not (mask & (1 if mode<=3 else 2)):continue
        code=16*mode+mask
        for alt in [{59:17,61:3,111:3}.get(code,int(mode<=3 and bool(mask&2)))]:
            line=subprocess.check_output(['./masks',str(16*mode+mask),'0','0',str(alt)],text=True).strip()
            if int(line.split()[1]):break
        print(line,alt,flush=True)
