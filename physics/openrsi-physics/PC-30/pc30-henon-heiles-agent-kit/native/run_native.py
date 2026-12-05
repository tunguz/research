"""Build and run the published Hénon–Heiles screening kernel with a local stock checker."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from time import monotonic


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build_kernel(search, compiler):
    command = [compiler, "-std=c2x", "-O3", "-fPIC", "-shared", "fixed96.c", "-o", "fixed96.so"]
    attempt = subprocess.run(command, cwd=search, capture_output=True, text=True)
    if attempt.returncode:
        # Apple Clang on arm64 needs an explicit width for the signed _BitInt(256) product.
        command[1:1] = ["-Xclang", "-fexperimental-max-bitint-width=256"]
        attempt = subprocess.run(command, cwd=search, capture_output=True, text=True)
        if attempt.returncode:
            raise SystemExit(attempt.stderr)
    return command


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path, required=True, help="locally acquired Problem 30 tests/check.py")
    parser.add_argument("--certificate", type=Path, required=True, help="certificate.json or its containing directory")
    parser.add_argument("--output", type=Path, required=True, help="a fresh output directory for logs and task results")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--compiler", default="clang")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--compare", action="store_true", help="compare 28 complete returns against stock arithmetic")
    modes.add_argument("--indices", nargs="+", type=int, help="screen only these zero-based h-set indices")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    checker = args.checker.resolve(strict=True)
    cert = args.certificate.resolve(strict=True)
    if cert.is_dir():
        cert = cert / "certificate.json"
    if cert.name != "certificate.json":
        parser.error("--certificate must identify a file named certificate.json")
    cert_data = cert.read_bytes()
    cert_hash = hashlib.sha256(cert_data).hexdigest()
    doc = json.loads(cert_data)
    settings = doc["integrator"]
    if (settings["bits"], settings["tm_degree"], settings["order"]) != (96, 2, 24):
        parser.error("this native kernel is specialized for bits=96, tm_degree=2, order=24")
    if args.indices and any(i < 0 or i >= len(doc["hsets"]) for i in args.indices):
        parser.error("index out of h-set range")
    if sys.byteorder != "little":
        parser.error("the archived byte packing requires a little-endian host")
    if shutil.which(args.compiler) is None:
        parser.error(f"compiler unavailable: {args.compiler}")
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    tasks = out / "tasks.json"
    mode = "compare" if args.compare else "subset" if args.indices else "full"
    env = {**os.environ, "HH_SEARCH_FIXED96": "1", "PYTHONDONTWRITEBYTECODE": "1",
           "RSI_CHECK_WORKERS": str(args.workers)}
    # search/resolution.py imports check.py from the parent of its own directory.
    with tempfile.TemporaryDirectory(prefix="hh-native-") as temp:
        scratch = Path(temp)
        search = scratch / "search"
        shutil.copytree(Path(__file__).resolve().with_name("search"), search)
        local_checker = scratch / "check.py"
        shutil.copyfile(checker, local_checker)
        staged = scratch / "certificate"
        staged.mkdir()
        (staged / "certificate.json").write_bytes(cert_data)
        compile_command = build_kernel(search, args.compiler)
        if args.compare:
            command = [sys.executable, "fast_bounds.py", str(staged), "--compare"]
        elif args.indices:
            command = [sys.executable, "fast_bounds.py", str(staged), "--out", str(tasks),
                       "--indices", *map(str, args.indices), "--workers", str(args.workers)]
        else:
            command = [sys.executable, "validate_screen.py", str(staged), str(tasks),
                       "--run", "--workers", str(args.workers)]
        start = monotonic()
        log = out / "replay.log"
        with log.open("w", encoding="utf-8") as handle:
            with subprocess.Popen(command, cwd=search, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True) as process:
                for line in process.stdout:
                    print(line, end="", flush=True)
                    handle.write(line)
                    handle.flush()
                status = process.wait()
        receipt = {"mode": mode, "certificate_sha256": cert_hash, "checker_sha256": sha256(local_checker),
                   "certificate": str(cert), "checker": str(checker),
                   "workers": args.workers, "compile_command": compile_command, "command": command,
                   "seconds": round(monotonic() - start, 2), "exit_code": status}
        if args.indices and status == 0:
            records = json.loads(tasks.read_bytes())["tasks"]
            errors = [[key, target, result[2]] for key, (results, _, _) in records.items()
                      for target, result in results.items() if not result[0]]
            receipt.update(failed_subtasks=errors, indices=args.indices)
            if errors:
                status = 1
        if mode == "full" and status == 0:
            prefix = "Complete independent integer-kernel verification "
            lines = log.read_text(encoding="utf-8").splitlines()
            audits = [json.loads(line[len(prefix):]) for line in lines if line.startswith(prefix)]
            if len(audits) != 1 or audits[0]["sha256"] != receipt["certificate_sha256"]:
                status = 1
            else:
                receipt["audit"] = audits[0]
        receipt["success"] = status == 0
        (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        return status


if __name__ == "__main__":
    raise SystemExit(main())
