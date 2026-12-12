"""Replay both final theorems and their dependencies from an empty environment.

Run lean/verify.py first. Export files are large, gated and transient.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verify import OFFICIAL, HERE, MODULES, environment, source_parts


def main():
    _, definitions, prop = source_parts()
    environment()
    audit = OFFICIAL / "audit"
    source = audit / "Comparison.lean"
    compiled = source.with_suffix(".olean")
    contents = source.read_text()
    if (compiled.stat().st_mtime_ns < source.stat().st_mtime_ns
            or not contents.startswith(definitions) or prop not in contents
            or any((HERE / (name + ".lean.inc")).read_text() not in contents for name in MODULES)):
        raise SystemExit("Run python3 -B lean/verify.py to regenerate the current proof")
    print("Source SHA256", sha256(source.read_bytes()).hexdigest(), flush=True)
    os.environ["LEAN_PATH"] += os.pathsep + str(audit)
    replay(audit, "Comparison", ["PC3461.non_affine_exists", "PC3461.not_affine_target"])


def replay(audit, module, targets):
    """Check the specified declarations from a freshly built Lean module."""
    with TemporaryDirectory(dir=audit) as directory:
        export = Path(directory) / "proof.ndjson"
        print("Exporting", *targets, flush=True)
        with export.open("wb") as out:
            subprocess.run(["leanexport", module, "--", *targets],
                           stdout=out, check=True, cwd=audit)
        print("Exported bytes", export.stat().st_size, flush=True)
        config = Path(directory) / "nanoda.json"
        config.write_text(json.dumps({
            "use_stdin": False, "export_file_path": str(export), "num_threads": 4,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True, "string_extension": True,
        }))
        checkers = [
            ["leanchecker", "--from-export", str(export)],
            ["nanoda_bin", str(config)],
        ]
        jobs = [(cmd[0], subprocess.Popen(cmd, cwd=directory)) for cmd in checkers]
        results = [(name, proc.wait()) for name, proc in jobs]
        for name, status in results:
            print(name, "exit code", status, flush=True)
        if any(code for name, code in results):
            raise SystemExit("An export checker failed")
        print("PASS  exported declarations replayed in Lean and Nanoda")


if __name__ == "__main__":
    main()
