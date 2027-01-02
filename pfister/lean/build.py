"""Rebuild all local modules in dependency order under env.sh."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import re
import subprocess
from graphlib import TopologicalSorter

def compile_module(name):
    source = Path(*name.split(".")).with_suffix(".lean")
    output = Path(".build") / source.with_suffix(".olean")
    print(f"Checking {source}", flush=True)
    subprocess.run(["lean", "-DwarningAsError=true", "-o", output, source], check=True)

def main():
    modules = {}
    for source in Path("Ring").glob("*.lean"):
        imports = re.findall(r"^import (Ring\.\w+)", source.read_text(), re.MULTILINE)
        modules["Ring." + source.stem] = imports
    graph = TopologicalSorter(modules)
    graph.prepare()
    jobs = {}
    with ThreadPoolExecutor(max_workers=3) as pool:
        while graph.is_active():
            for name in graph.get_ready():
                jobs[pool.submit(compile_module, name)] = name
            done, _ = wait(jobs, return_when=FIRST_COMPLETED)
            for job in done:
                job.result()
                graph.done(jobs.pop(job))

if __name__ == "__main__":
    main()
