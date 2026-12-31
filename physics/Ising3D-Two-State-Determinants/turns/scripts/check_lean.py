#!/usr/bin/env python3
"""Replay the proof DAG with bounded concurrency and audit all declarations.

Run via check.sh under lake env. Upstream dependencies are built by Lake.
Only cache a module when its sources, transitive project dependencies,
toolchain and package pins are unchanged and the artifact hash still matches.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

root = Path(__file__).resolve().parents[1]
os.chdir(root)
out = (root / ".lake" / "proof").resolve()
out.mkdir(parents=True, exist_ok=True)
(out / "Turns").mkdir(exist_ok=True)
jobs = int(os.getenv("TURNS_JOBS", "3"))
env = os.environ.copy()
paths = env["LEAN_PATH"].split(os.pathsep)
# Never fall back to a development copy of a project module.
env["LEAN_PATH"] = os.pathsep.join([str(out)] + [
    s for s in paths if s and root / ".lake" / "build" not in Path(s).absolute().parents
])
env["LEAN_NUM_THREADS"] = os.getenv("TURNS_THREADS", "1")
lean = str(Path(env["LEAN_SYSROOT"]) / "bin" / "lean")
pins = subprocess.check_output([lean, "--version"], env=env)
for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
    pins += Path(name).read_bytes()
src = {p.stem: p for p in sorted(Path("Turns").glob("*.lean"))}
src["Turns"] = Path("Turns.lean")
edges = {}
keys = {}
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def discover(k):
    if k in keys:
        return keys[k]
    data = src[k].read_bytes()
    links = sorted(set(re.findall(rb"^import Turns\.([\w']+)\b", data, re.M)))
    edges[k] = [s.decode() for s in links]
    pre = "".join(discover(d) for d in edges[k])
    keys[k] = hashlib.sha256(pins + pre.encode() + data).hexdigest()
    return keys[k]

def build(k):
    path = out / src[k].with_suffix(".olean")
    stamp = path.with_suffix(".digest")
    if stamp.exists() and path.exists() and stamp.read_text() == keys[k] + digest(path):
        return True
    stamp.unlink(missing_ok=True)
    log = path.with_suffix(".log")
    start = time.monotonic()
    with log.open("w") as f:
        result = subprocess.run([lean, "-s", "262144", "-o", str(path), str(src[k])], env=env,
                                stdout=f, stderr=subprocess.STDOUT)
    if result.returncode:
        print(f"Failed {k}. See {log}", flush=True)
        with log.open(errors="replace") as f:
            print(f.read(2500), flush=True)
        return False
    stamp.write_text(keys[k] + digest(path))
    print(f"Checked {k} in {time.monotonic()-start:.1f}s", flush=True)
    return True

partial = len(sys.argv) > 1
for k in sys.argv[1:] or ["Turns"]:
    discover(k)
if not partial and keys.keys() != src.keys():
    sys.exit("Unimported modules: " + ", ".join(sorted(src.keys() - keys.keys())))
todo, active, done = set(keys), {}, set()
# Favor long chains, breaking ties deterministically.
depth = {k: 0 for k in keys}
for k in reversed(keys):
    for d in edges[k]:
        depth[d] = max(depth[d], depth[k] + 1)
with ThreadPoolExecutor(max_workers=jobs) as pool:
    while active or todo:
        ready = sorted((k for k in todo if done.issuperset(edges[k])),
                       key=lambda k: (-depth[k], k))
        for k in ready[:jobs-len(active)]:
            active[pool.submit(build, k)] = k
            todo.remove(k)
        if not active:
            break
        for future in wait(active, return_when=FIRST_COMPLETED).done:
            k = active.pop(future)
            if future.result():
                done.add(k)

if done != set(keys):
    sys.exit(f"Checked {len(done)} of {len(keys)} modules. Remaining: " +
             ", ".join(sorted(set(keys) - done)[:16]))
print(f"All {len(done)} selected modules built.", flush=True)
if not partial:
    subprocess.run([lean, "-s", "262144", "Audit.lean"], env=env, check=True)

