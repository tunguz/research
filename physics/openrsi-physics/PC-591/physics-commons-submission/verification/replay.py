#!/usr/bin/env python3
"""Time the pinned PC-591 official runner in a private task checkout (Python 3.9+)."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import shutil
import signal
import subprocess
import sys
import time
from datetime import datetime, timezone
from decimal import Decimal

BUDGET = 180.0
CURRENT_BOUND = Decimal("1.533854377386614")
REVISION = "d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9"
BLOBS = {
    "tests/run_check.py": "1a00b4ee2669a9e1690cd9a109eaa3834269e799",
    "tests/verifier/check.py": "c654fb1e24a18ffc332b2c4f9855c38d63fe28bd",
    "tests/verifier/records.json": "a25adbef91cfe188de46100c36aec7a00caa82e7",
}

def hashes(path):
    data = path.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()
    return {"git_blob": blob, "sha256": hashlib.sha256(data).hexdigest()}

def check_task_files(task):
    digests = {}
    for name, expected in BLOBS.items():
        actual = hashes(task / name)
        if actual["git_blob"] != expected:
            raise ValueError("Unexpected Git blob for " + name + ". Get the pinned official files.")
        digests[name] = actual
    return digests

def hardware():
    model = platform.processor() or platform.machine()
    if sys.platform == "darwin":
        try:
            model = subprocess.check_output(["/usr/sbin/sysctl", "-n", "machdep.cpu.brand_string"],
                                            text=True, timeout=3).strip() or model
        except (subprocess.SubprocessError, OSError):
            pass
    if sys.platform.startswith("linux") and Path("/proc/cpuinfo").is_file():
        for line in Path("/proc/cpuinfo").read_text(errors="replace").splitlines():
            if line.startswith("model name") or line.startswith("Hardware"):
                model = line.partition(":")[2].strip()
                break
    return {"platform": platform.platform(), "machine": platform.machine(), "cpu_model": model,
            "logical_cpus_visible": os.cpu_count(),
            "cpu_affinity_count": len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None}

def stop_tree(process):
    if os.name == "posix":
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    elif os.name == "nt":
        try:
            subprocess.run(["taskkill", "/PID", str(process.pid), "/T", "/F"],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=10, check=False)
        except (OSError, subprocess.SubprocessError):
            pass
    if process.poll() is None:
        process.kill()
    process.wait()

def timed_run(command, cwd, env, output):
    options = {"start_new_session": True} if os.name == "posix" else {}
    if os.name == "nt":
        options["creationflags"] = subprocess.CREATE_NEW_PROCESS_GROUP
    with (output / "stdout.txt").open("xb") as stdout, (output / "stderr.txt").open("xb") as stderr:
        started = time.monotonic_ns()
        process = subprocess.Popen(command, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                   stdout=stdout, stderr=stderr, **options)
        try:
            remaining = max(0.0, BUDGET - (time.monotonic_ns() - started) / 1e9)
            process.wait(timeout=remaining)
            timed_out = False
        except subprocess.TimeoutExpired:
            timed_out = True
            stop_tree(process)
        except BaseException:
            stop_tree(process)
            raise
        elapsed = (time.monotonic_ns() - started) / 1e9
        return process.returncode, elapsed, timed_out

def checker_json(path):
    """The fresh verifier log is normally a single JSON object; stdout may also contain progress."""
    if not path.exists():
        return None
    raw = path.read_text(encoding="utf-8-sig", errors="replace").strip()
    try:
        full = json.loads(raw)
    except ValueError:
        full = None
    if isinstance(full, dict) and {"valid", "milestone", "objective"} <= full.keys():
        return full
    for line in reversed(raw.splitlines()):
        try:
            item = json.loads(line)
        except ValueError:
            continue
        if isinstance(item, dict) and {"valid", "milestone", "objective"} <= item.keys():
            return item
    return None

def classify(output, returncode, wall, timed_out):
    result = {"within_180_seconds": not timed_out and wall <= BUDGET,
              "valid": None, "milestone": None, "objective": None,
              "beats_existing_upper_float": None, "timed_l3_improvement": False}
    if timed_out or wall > BUDGET:
        return dict(result, status="timeout" if timed_out else "over_budget")
    if returncode:
        return dict(result, status="runner_error")
    logs = output / "grader"
    reward_path = logs / "reward.json"
    if not reward_path.exists():
        return dict(result, status="missing_reward")
    reward = json.loads(reward_path.read_text(encoding="utf-8-sig"))
    if not isinstance(reward, dict) or "valid" not in reward or "milestone" not in reward:
        return dict(result, status="malformed_reward")
    if type(reward["valid"]) not in (int, bool) or reward["valid"] not in (0, 1):
        return dict(result, status="malformed_reward")
    result.update(valid=bool(reward["valid"]), milestone=reward["milestone"])
    if not result["valid"]:
        return dict(result, status="invalid")
    grade = reward.get("score")
    if type(grade) not in (int, float) or not math.isfinite(grade) or grade <= 0:
        return dict(result, status="malformed_reward")

    # The canonical runner's reward.json is the grading record. Cross-check any
    # separately emitted checker verdict before treating that score as an objective.
    checks = []
    for path in (logs / "check_output.txt", output / "stdout.txt"):
        verdict = checker_json(path)
        if path == logs / "check_output.txt" and path.exists() and verdict is None:
            return dict(result, status="unreadable_checker_log")
        if verdict is not None:
            checks.append(verdict)
    for verdict in checks:
        if (verdict["valid"] is not True or verdict["milestone"] != result["milestone"]
                or type(verdict["objective"]) not in (int, float)
                or verdict["objective"] != grade or verdict.get("score") != grade
                or (result["milestone"] == "L3" and verdict.get("improves_record") is not True)):
            return dict(result, status="inconsistent_verdict")
    improved = Decimal(str(grade)) < CURRENT_BOUND
    result.update(objective=grade, beats_existing_upper_float=improved,
                  timed_l3_improvement=result["milestone"] == "L3" and improved,
                  verdict_sources=["grader/reward.json"] + (["checker output"] if checks else []))
    return dict(result, status="timed_l3_improvement" if result["timed_l3_improvement"] else "timed_valid")

def replay(task, submission, output):
    output.mkdir(parents=True, exist_ok=False)
    receipt = {"schema": "pc591-official-replay-v1", "started_utc": datetime.now(timezone.utc).isoformat(),
               "budget_seconds": BUDGET, "public_baseline_upper_float": str(CURRENT_BOUND),
               "reference_revision": REVISION, "host": hardware(),
               "python_executable": sys.executable, "python_version": sys.version,
               "python_implementation": platform.python_implementation(),
               "submission_source": str(submission), "private_task": str(task)}
    try:
        receipt["task_file_hashes"] = check_task_files(task)
        source = submission / "certificate.json"
        frozen = output / "input"
        frozen.mkdir()
        shutil.copyfile(source, frozen / source.name)
        receipt["certificate_sha256"] = hashes(frozen / source.name)["sha256"]
        logs = output / "grader"
        logs.mkdir()
        env = os.environ.copy()
        env.update(PC_SUBMISSION=str(frozen), PC_VERIFIER_LOGS=str(logs))
        command = [sys.executable, "-I", str(task / "tests/run_check.py")]
        receipt.update(command=command, cwd=str(task), PC_SUBMISSION=str(frozen), PC_VERIFIER_LOGS=str(logs))
        rc, wall, timed_out = timed_run(command, task, env, output)
        receipt.update(exit_code=rc, wall_seconds=wall, timed_out=timed_out)
        receipt.update(classify(output, rc, wall, timed_out))
        if hashes(frozen / source.name)["sha256"] != receipt["certificate_sha256"]:
            raise ValueError("The measured certificate changed during the run")
        if receipt["task_file_hashes"] != check_task_files(task):
            raise ValueError("Task files changed during the run")
    except (OSError, ValueError, TypeError, OverflowError, subprocess.SubprocessError) as exc:
        receipt.update(status="replay_error", error=str(exc), timed_l3_improvement=False)
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    return receipt

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--task", required=True, type=Path, help="private official tasks/PC-000591 directory")
    parser.add_argument("--submission", required=True, type=Path, help="directory containing certificate.json")
    parser.add_argument("--output", required=True, type=Path, help="new receipt directory; must not exist")
    args = parser.parse_args()
    try:
        receipt = replay(args.task.resolve(), args.submission.resolve(), args.output.resolve())
    except OSError as exc:
        parser.exit(2, str(exc) + "\n")
    print(json.dumps({k: receipt[k] for k in ("status", "wall_seconds", "milestone", "objective", "error")
                      if k in receipt}))
    return 0 if receipt["status"] in {"timed_valid", "timed_l3_improvement"} else 1

if __name__ == "__main__":
    sys.exit(main())
