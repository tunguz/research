#!/usr/bin/env python3
"""Replay one Hénon–Heiles certificate with a pinned, unmodified private checker."""
import argparse
from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import re
import signal
import subprocess
import sys
import tempfile
import time


CHECKER_BLOB = "1a2e8248d06284507a910e99bc51a9e97e778a30"
HISTORIC_SHA256 = "b298d6cf4bb78883f90d2257798184f40b63784525f1d75853698fc309eafc16"
TARGET = Fraction("0.04605276")
MAX_CERTIFICATE_BYTES = 4 * 1024 * 1024


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def read_verdict(path):
    # Official stdout may contain both a bare JSON line and a final VERDICT line.
    results = []
    for line in path.read_text(errors="replace").splitlines():
        line = line.strip()
        if line.startswith("VERDICT:"):
            line = line.split(":", 1)[1].strip()
        try:
            obj = json.loads(line)
        except ValueError:
            continue
        if isinstance(obj, dict) and "valid" in obj:
            results.append(obj)
    if not results:
        raise ValueError("No checker verdict in stdout.")
    if any(result != results[-1] for result in results):
        raise ValueError("Conflicting checker verdicts in stdout.")
    return results[-1]


def validate(verdict, certificate, records_hash):
    if verdict.get("valid") is not True:
        raise ValueError("Official checker rejected the certificate: " + str(verdict.get("message", "")))
    if verdict.get("level") != "A":
        raise ValueError("Unexpected certification level.")
    energy = certificate["E"]
    certified = verdict.get("certified_E")
    if not isinstance(certified, (str, int)) or isinstance(certified, bool):
        raise ValueError("Checker did not return an exact energy.")
    if Fraction(certified) != Fraction(energy):
        raise ValueError("Checker certified a different energy.")
    message = verdict["message"]
    count = re.search(r"\ball (\d+) covering relations verified\b", message)
    if not count or int(count[1]) != len(certificate["coverings"]):
        raise ValueError("Checker did not confirm every requested covering.")
    entropy = verdict.get("entropy_lower_bound")
    if type(entropy) not in (int, float) or not math.isfinite(entropy) or entropy <= 0:
        raise ValueError("Missing positive certified entropy lower bound.")
    if records_hash is None:
        if "records: built-in copy (no organiser records file)" not in message:
            raise ValueError("Could not confirm isolated built-in scoring records.")
    elif verdict.get("records_version") != records_hash[:12] or "built-in copy" in message:
        raise ValueError("Checker did not use the supplied scoring records.")


def get_args():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--checker", type=Path, required=True, help="Private official tests/check.py")
    p.add_argument("--certificate", type=Path, required=True, help="Input certificate.json")
    p.add_argument("--output", type=Path, required=True, help="New directory for receipt and stdout/stderr")
    p.add_argument("--workers", type=int, choices=range(1, 9), default=1)
    p.add_argument("--timeout", type=int, default=3600, metavar="SECONDS", help="Wall limit, 1–3600 (default 3600)")
    p.add_argument("--records", type=Path, help="Optional explicit organiser records.json for scoring")
    args = p.parse_args()
    if not 1 <= args.timeout <= 3600:
        p.error("--timeout must be 1–3600 seconds")
    if os.name == "nt" and args.workers > 1:
        p.error("Use --workers 1 on Windows (the stock pool requires POSIX fork)")
    return args


def run(args, out, receipt):
    checker = args.checker.read_bytes()
    checker_hash = sha256(checker)
    blob = git_blob(checker)
    receipt.update(checker_sha256=checker_hash, checker_git_blob=blob)
    if blob != CHECKER_BLOB and checker_hash != HISTORIC_SHA256:
        raise ValueError("Checker does not match either pinned official identity.")
    with args.certificate.open("rb") as src:
        raw = src.read(MAX_CERTIFICATE_BYTES + 1)
    if len(raw) > MAX_CERTIFICATE_BYTES:
        raise ValueError("Certificate exceeds the 4 MiB task file cap.")
    receipt["certificate_sha256"] = sha256(raw)
    cert = json.loads(raw)
    if not isinstance(cert["E"], (str, int)) or isinstance(cert["E"], bool):
        raise ValueError("Expected an exact rational energy (string or integer).")
    energy = Fraction(cert["E"])
    receipt.update(input_energy=str(energy), input_hsets=len(cert["hsets"]),
                   input_coverings=len(cert["coverings"]), input_strictly_below_target=energy < TARGET)
    records = args.records.read_bytes() if args.records else None
    records_hash = sha256(records) if records is not None else None
    receipt.update(scoring_records="explicit file" if records is not None else "built-in",
                   scoring_file_sha256=records_hash)
    with tempfile.TemporaryDirectory(prefix="pc30-replay-") as tmp:
        base = Path(tmp)
        (base / "check.py").write_bytes(checker)
        sub = base / "submission"
        sub.mkdir()
        (sub / "certificate.json").write_bytes(raw)
        if records is not None:
            (base / "private").mkdir()
            (base / "private" / "records.json").write_bytes(records)
        env = {k: os.environ[k] for k in ("SYSTEMROOT", "WINDIR", "SYSTEMDRIVE") if k in os.environ}
        env.update(PATH=os.defpath, HOME=tmp, TMPDIR=tmp, TMP=tmp, TEMP=tmp,
                   RSI_CHECK_WORKERS=str(args.workers), HH_CHECK_ALL="1")
        cmd = [sys.executable, "-I", "check.py", "submission"]
        receipt["command"] = cmd
        started = time.monotonic()
        with (out / "stdout.txt").open("wb") as stdout, (out / "stderr.txt").open("wb") as stderr:
            proc = subprocess.Popen(cmd, cwd=tmp, env=env, stdout=stdout, stderr=stderr,
                                    start_new_session=os.name == "posix")
            try:
                proc.wait(timeout=max(0, args.timeout - (time.monotonic() - started)))
            except (subprocess.TimeoutExpired, KeyboardInterrupt) as exc:
                if os.name == "posix":
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                else:
                    proc.kill()
                proc.wait()
                if isinstance(exc, KeyboardInterrupt):
                    raise
                raise ValueError(f"Official replay exceeded the {args.timeout}-second deadline.") from exc
            finally:
                receipt.update(exit_code=proc.returncode, wall_seconds=round(time.monotonic() - started, 3))
    if proc.returncode != 0:
        raise ValueError(f"Checker exited with code {proc.returncode}.")
    verdict = read_verdict(out / "stdout.txt")
    receipt["verdict"] = verdict
    validate(verdict, cert, records_hash)
    receipt.update(accepted=True, certified_strictly_below_target=energy < TARGET)


def main():
    args = get_args()
    out = args.output.resolve()
    try:
        out.mkdir(parents=True, exist_ok=False)
    except OSError as exc:
        sys.exit(f"Cannot create an unused output directory: {exc}")
    receipt = dict(accepted=False, started_utc=datetime.now(timezone.utc).isoformat(),
                   workers=args.workers, timeout_seconds=args.timeout, python=sys.version,
                   platform=platform.platform(), checker_path=str(args.checker.resolve()),
                   certificate_path=str(args.certificate.resolve()), strict_target=str(TARGET))
    try:
        run(args, out, receipt)
    except (ValueError, KeyError, TypeError, OSError, ZeroDivisionError) as exc:
        receipt["error"] = str(exc)
    except KeyboardInterrupt:
        receipt["error"] = "Interrupted by operator."
    finally:
        for name in ("stdout", "stderr"):
            log_file = out / f"{name}.txt"
            if log_file.exists():
                receipt[f"{name}_sha256"] = sha256(log_file.read_bytes())
        (out / "receipt.json").write_text(json.dumps(receipt, indent=2, allow_nan=False) + "\n")
    print(json.dumps({k: receipt[k] for k in ("accepted", "certified_strictly_below_target", "error")
                      if k in receipt}, ensure_ascii=False))
    return 0 if receipt["accepted"] else 1


if __name__ == "__main__":
    sys.exit(main())
