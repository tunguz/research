#!/usr/bin/env python3
"""Continue the archived 199/200 Hénon–Heiles construction at one nearby energy."""
import argparse
from decimal import Decimal, InvalidOperation
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from time import monotonic

PHASE_WEIGHTS = [".003213", ".002779", ".007321", ".014560"]
CHECKER_BLOB = "1a2e8248d06284507a910e99bc51a9e97e778a30"
CHECKER_SHA = "b298d6cf4bb78883f90d2257798184f40b63784525f1d75853698fc309eafc16"


def run(script, arguments, output, log):
    output = Path(output)
    if output.exists() or log.exists():
        raise SystemExit(f"Existing output or log for {script}. Use a new run directory for a new attempt.")
    command = [sys.executable, str(Path("search") / script), *[str(v) for v in arguments]]
    print(f"Running {script}. Output goes to {log}", flush=True)
    start = monotonic()
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", VECLIB_MAXIMUM_THREADS="1",
               HH_SEARCH_FIXED96="1")
    with log.open("x") as stream:
        result = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT, env=env)
        stream.write(f"\nElapsed wall time {monotonic()-start:.2f} s. Exit {result.returncode}.\n")
    if result.returncode or not output.is_file():
        raise SystemExit(f"{script} produced no complete output. Inspect {log} before changing the fit.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("energy", help="terminating decimal, e.g. 0.04605275")
    ap.add_argument("stage", choices=("geometry", "transfer", "smooth", "budget", "candidate"))
    ap.add_argument("--run", type=Path, help="working output directory, default runs/<energy>")
    ap.add_argument("--workers", type=int, default=1)
    a = ap.parse_args()
    try:
        E = Decimal(a.energy)
    except InvalidOperation:
        ap.error("energy must be a finite decimal")
    if not E.is_finite() or not 0 < Fraction(E) < Fraction(1, 6) or a.workers < 1:
        ap.error("specify positive energy below escape and at least one worker")
    energy = format(E, "f")
    if "." in energy:
        energy = energy.rstrip("0").rstrip(".")
    out = a.run or Path("runs") / energy
    out.mkdir(parents=True, exist_ok=True)
    note = out / "energy.txt"
    if note.exists() and note.read_text().strip() != energy:
        ap.error("this run directory stores a different energy")
    note.write_text(energy + "\n")
    if not Path("trials/geo.0460527.pkl").is_file():
        ap.error("run from the extracted generation workspace")
    if not Path("search/map.so").is_file():
        ap.error("first compile search/map.so with build_search_map.py")
    if a.stage in {"budget", "candidate"}:
        ck = Path("check.py")
        if not ck.is_file():
            ap.error("place the official check.py in the search workspace root")
        raw = ck.read_bytes()
        git_blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        if hashlib.sha256(raw).hexdigest() != CHECKER_SHA and git_blob != CHECKER_BLOB:
            ap.error("this search stage needs the pinned official check.py")
        if not Path("search/fixed96.so").is_file():
            ap.error("compile search/fixed96.so first")
    stem = out / "geometry"
    ch, datum = out / "geometry-ch.pkl", out / "geometry-datum.pkl"
    tr, sm, pre = out / "transfer.pkl", out / "smooth.pkl", out / "strict-pre.pkl"
    if a.stage == "geometry":
        run("predict_energy.py", [energy, stem, "--fast", "--weights", *PHASE_WEIGHTS, "--power", "2.45"],
            datum, out / "geometry.log")
        if not ch.is_file():
            raise SystemExit("Geometry lacks chord frames")
    elif a.stage == "transfer":
        run("transfer_shapes.py", ["trials/p5276-ch.pkl", "trials/p5276-datum.pkl", "trials/best5276-shape.pkl",
                                   ch, datum, tr, "--weights", *PHASE_WEIGHTS, "--steps", "45"], tr, out / "transfer.log")
    elif a.stage == "smooth":
        first = out / "smooth-first.pkl"
        run("smooth_faces.py", [ch, datum, tr, first, "--rounds", "3"], first, out / "smooth-first.log")
        run("smooth_faces.py", [ch, datum, first, sm, "--rounds", "4"], sm, out / "smooth.log")
    elif a.stage == "budget":
        run("build_budget.py", [ch, datum, sm, out / "strict", "--no-opt", "--skip-join", "--workers", a.workers,
                               "--gain", "1.0009", "--alloc", ".07", "--redist", ".9996"], pre, out / "budget.log")
    else:
        log = out / "candidate.log"
        proposal = out / "candidate" / "certificate.json"
        run("macro_balance.py", [ch, datum, pre, out / "candidate", "--workers", a.workers,
                                 "--reference", "trials/mfix5276"], proposal, log)
        if "corner checks 0 failures []" not in log.read_text():
            raise SystemExit(f"Mesh preflight failed. Keep {proposal} as a failed search attempt.")
        if Fraction(json.loads(proposal.read_text())["E"]) != Fraction(energy):
            raise SystemExit("Energy in the proposed certificate does not match the requested energy")
        print(f"Mesh preflight passed. Replay the full official checker on {proposal.parent}.")


if __name__ == "__main__":
    main()
