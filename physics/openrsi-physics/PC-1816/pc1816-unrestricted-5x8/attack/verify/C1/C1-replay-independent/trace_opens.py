#!/usr/bin/env python3
"""Run a followup script under an audit hook and record every file it opens.

Usage: python -B trace_opens.py OUT.json SCRIPT [script args...]
The script runs as __main__ with cwd unchanged; its stdout is passed through.
Only paths outside the interpreter's own installation are recorded, so the
result is the script's non-stdlib dependency closure (sources + data files).
"""
import json
import os
import runpy
import sys

out, script, args = sys.argv[1], os.path.abspath(sys.argv[2]), sys.argv[3:]
prefixes = tuple({os.path.realpath(p) for p in (sys.prefix, sys.base_prefix,
                                                 sys.exec_prefix, sys.base_exec_prefix)})
opened = []


def hook(event, payload):
    if event == "open" and payload and isinstance(payload[0], (str, bytes, os.PathLike)):
        p = os.fsdecode(payload[0])
        rp = os.path.realpath(p)
        if not rp.startswith(prefixes) and rp not in opened:
            opened.append(rp)


sys.addaudithook(hook)
sys.argv = [script] + args
sys.path.insert(0, os.path.dirname(script))
status = 0
try:
    runpy.run_path(script, run_name="__main__")
except SystemExit as exc:      # argparse / explicit exits
    status = exc.code if isinstance(exc.code, int) else (0 if exc.code is None else 1)
finally:
    sys.stdout.flush()
    with open(out + ".tmp", "w") as f:   # also recorded by the hook; filtered below
        json.dump({"script": script, "args": args, "status": status,
                   "python": sys.version.split()[0],
                   "opened_outside_stdlib": [p for p in opened
                                             if not p.endswith((out + ".tmp", out))]},
                  f, indent=2)
    os.replace(out + ".tmp", out)
