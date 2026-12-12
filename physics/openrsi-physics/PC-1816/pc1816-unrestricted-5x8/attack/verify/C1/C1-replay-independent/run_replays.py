#!/usr/bin/env python3
"""Fresh replays of Astra's followup scripts (at most 2 concurrent processes).

Every run uses cwd = followup/ and `-B` (no bytecode written anywhere).
stdout/stderr go to logs/replay/<tag>.out/.err; an index with return codes,
interpreter versions, env and wall times goes to logs/replay_index.json.
"""
import json
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
FOLLOWUP = Path("/Users/tunguz/Research/physics/openrsi-physics/PC-1816/"
                "pc1816-unrestricted-5x8/followup")
PY39 = "/usr/bin/python3"
PY313 = "/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python"
LOG = HERE / "logs" / "replay"
P4 = "../nonmax/results/cegar_P4B11_state.json"
B8 = "../nonmax/results/cegar_B8_state.json"

THREE = {
    "eisenstein": ["check_eisenstein_products.py"],
    "witness": ["verify_real_analogue_witness.py"],
    "lowerbound": ["verify_real_analogue.py"],
}
METRIC = {
    "metric_4_distinct": ["check_metric_power_cores.py", "4", P4],
    "metric_4_coincident": ["check_metric_power_cores.py", "4", P4, "--allow-coincident"],
    "metric_5_distinct": ["check_metric_power_cores.py", "5", B8],
    "metric_5_coincident": ["check_metric_power_cores.py", "5", B8, "--allow-coincident"],
}


def jobs(which):
    out = []
    if "main" in which:   # exactly the track's "how to check" commands
        for tag, cmd in THREE.items():
            out.append((f"py39_{tag}", [PY39, "-B"] + cmd, {}))
    if "metric" in which:
        for tag, cmd in METRIC.items():
            out.append((f"py39_{tag}", [PY39, "-B"] + cmd, {}))
    if "seeds" in which:  # hash-randomisation robustness
        for seed in ("0", "1", "4242", "random"):
            for tag, cmd in THREE.items():
                out.append((f"py39_seed{seed}_{tag}", [PY39, "-B"] + cmd,
                            {"PYTHONHASHSEED": seed}))
    if "py313" in which:  # different interpreter
        for tag, cmd in {**THREE, **METRIC}.items():
            out.append((f"py313_{tag}", [PY313, "-B"] + cmd, {}))
    if "trace" in which:  # dependency closure via audit hook
        for tag, cmd in {**THREE, **METRIC}.items():
            trace_json = str(LOG / f"trace_{tag}.json")
            out.append((f"py39_trace_{tag}",
                        [PY39, "-B", str(HERE / "trace_opens.py"), trace_json] + cmd, {}))
    return out


def run(job):
    tag, cmd, extra = job
    env = dict(os.environ)
    env.pop("PYTHONHASHSEED", None)
    env.pop("PYTHONOPTIMIZE", None)
    env.update(extra)
    t0 = time.time()
    proc = subprocess.run(cmd, cwd=FOLLOWUP, env=env, capture_output=True, text=True)
    dt = time.time() - t0
    (LOG / f"{tag}.out").write_text(proc.stdout)
    (LOG / f"{tag}.err").write_text(proc.stderr)
    rec = {"tag": tag, "cmd": cmd, "cwd": str(FOLLOWUP), "env_extra": extra,
           "returncode": proc.returncode, "seconds": round(dt, 2),
           "stdout_bytes": len(proc.stdout), "stderr_bytes": len(proc.stderr)}
    print(json.dumps(rec), flush=True)
    return rec


def main():
    which = set(sys.argv[1:]) or {"main"}
    LOG.mkdir(parents=True, exist_ok=True)
    index_path = HERE / "logs" / "replay_index.json"
    index = json.loads(index_path.read_text()) if index_path.exists() else {}
    for v in (PY39, PY313):
        r = subprocess.run([v, "-c", "import sys;print(sys.version)"],
                           capture_output=True, text=True)
        index.setdefault("interpreters", {})[v] = r.stdout.strip()
    with ThreadPoolExecutor(max_workers=2) as pool:
        for rec in pool.map(run, jobs(which)):
            index.setdefault("runs", {})[rec["tag"]] = rec
            index_path.write_text(json.dumps(index, indent=2) + "\n")


if __name__ == "__main__":
    main()
