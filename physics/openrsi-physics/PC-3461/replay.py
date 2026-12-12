"""Verify the standalone PC-3461 files and replay both symbolic checks."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
entries = (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
for entry in entries:
    digest, name = entry.split("  ", 1)
    if sha256((root / name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"File changed since packaging: {name}")
print(f"PASS  {len(entries)} file checksums", flush=True)
for program, receipt in (("check_horizon.py", "replay.json"),
                         ("audit_five.py", "five-replay.txt")):
    result = subprocess.run([sys.executable, "-B", "-E", "-X", "utf8", program],
                            cwd=root, stdout=subprocess.PIPE, check=True)
    if result.stdout != (root / receipt).read_bytes():
        raise SystemExit(f"Output differs from {receipt} for {program}")
    print(f"PASS  {program} matched {receipt}", flush=True)
