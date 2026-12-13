"""Run under 'lake env python3 -B scripts/replay.py [library ...]'."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
locations = {"DoroPilot": root.parent, "DoroBridge": root / ".lake/generated",
             "DoroIntegration": root}


def replay(name):
    # Lean 4.36's batch checker can crash in Lean.findOLean after freeing a
    # previous module's imported regions. Keep each replay in its own process.
    output = subprocess.run(
        ["lean", "scripts/Replay.lean"], cwd=root, text=True, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, env={**os.environ, "LEAN_NUM_THREADS": "1",
                                       "DORO_REPLAY_MODULE": name})
    if output.returncode or f"replayed {name}" not in output.stdout.splitlines():
        raise RuntimeError(f"Replay failed for {name} ({output.returncode})\n{output.stdout}")
    return name


for library in sys.argv[1:] or locations:
    sources = locations[library] / library
    modules = [".".join(path.relative_to(locations[library]).with_suffix("").parts)
               for path in sorted(sources.rglob("*.lean"))]
    if sources.with_suffix(".lean").is_file():
        modules.append(library)
    if not modules:
        raise SystemExit(f"No Lean sources found for {library}")
    with ThreadPoolExecutor(max_workers=int(os.getenv("REPLAY_JOBS", "3"))) as workers:
        for name in workers.map(replay, modules):
            print("Replayed", name, flush=True)
    print(f"Replayed all {len(modules)} {library} modules.", flush=True)
