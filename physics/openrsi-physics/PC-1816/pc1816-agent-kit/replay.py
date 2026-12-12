#!/usr/bin/env python3
"""Replay the PC-1816 restricted theorem and controls from an unpacked kit."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
CONTROL = "projective/control-game.json"
DUALS = "dual/dual-list.json"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def integrity():
    entries = (ROOT / "SHA256SUMS").read_text().splitlines()
    for entry in entries:
        digest, filename = entry.split("  ", 1)
        require(sha256((ROOT / filename).read_bytes()).hexdigest() == digest,
                f"SHA-256 mismatch: {filename}")
    return len(entries)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, help="Write all replay outputs to a new JSON file")
    args = parser.parse_args()
    require(__debug__, "Run without -O or PYTHONOPTIMIZE.")
    require(sys.version_info >= (3, 9), "Python 3.9 or later is required.")
    report = {"python": sys.version.split()[0], "manifest_files_verified": integrity(), "checks": {}}

    def run(label, command, expected, status=0):
        proc = subprocess.run([sys.executable, "-B", *map(str, command)], cwd=ROOT,
                              capture_output=True, text=True)
        require(proc.returncode == status, f"{label} failed.\n{proc.stdout}\n{proc.stderr}")
        result = json.loads(proc.stdout)
        for key, value in expected.items():
            require(result.get(key) == value, f"{label}: unexpected {key} = {result.get(key)}")
        report["checks"][label] = result
        print(f"PASS  {label}", flush=True)
        return result

    run("Cabello's nine-setting construction and projective lower bound",
        ["projective/verify.py"], {"projective_bob_minimum_for_these_five_bases": 9,
                                  "assignments_unique_to_original": [8]*9,
                                  "original_masks_cover_all_assignments": True})
    run("Projective set-cover cross-check", ["tools/crosscheck_projective.py", CONTROL],
        {"eight_mask_cover_exists": False, "maximal_masks_in_relaxation": 225})
    run("Single separating matrix", ["dual/check_dual.py", "dual/example-separator.json"],
        {"word_count": 9, "special_rays": 8, "whole_planes": 1, "trace": "-1"})
    run("Full general-POVM certificate", ["dual/check_private_bound.py"],
        {"nonempty_generator_closures_checked_including_full_universe": 1026802,
         "supplied_duals": 926, "max_private_words_per_setting": 8,
         "settings_lower_bound": 9, "settings_upper_bound": 9})
    run("General POVMs from signed Fourier coordinates and necessary clauses",
        ["tools/crosscheck_general.py"], {"maximum_private_words_per_finite_POVM": 8,
                                         "minimal_clauses": 916})
    run("General POVMs by adding Alice words", ["tools/transposed_audit.py", CONTROL, DUALS],
        {"unseparated_type_intersections": 40773, "max_private_words_per_Bob_POVM": 8})
    run("Positive control through the effect-matrix checker",
        ["tools/check_effects.py", "--control", "--max-settings", "9"],
        {"classical_assignments_surviving": 0, "killed_per_setting": [50]*9})

    with TemporaryDirectory() as tmp:
        settings = Path(tmp) / "effects.json"
        subprocess.run([sys.executable, "-B", "tools/check_effects.py", "--write-control", str(settings)],
                       cwd=ROOT, check=True)
        example = json.loads(settings.read_text())
        example["bob"].pop()
        settings.write_text(json.dumps(example))
        negative = run("Delete one Bob setting; recover a perfect classical response",
                       ["tools/check_effects.py", "--effects", settings, "--max-settings", "8"],
                       {"classical_assignments_surviving": 8}, status=1)
        require(negative["classical_example_zero_based"] is not None, "Missing classical response")
        broken = Path(tmp) / "truncated-duals.json"
        broken.write_text(json.dumps(json.loads((ROOT / DUALS).read_text())[:1]))
        bad = subprocess.run([sys.executable, "-B", "tools/transposed_audit.py", CONTROL, str(broken)],
                             cwd=ROOT, capture_output=True, text=True)
        require(bad.returncode != 0 and "leaves nine private words unseparated" in bad.stderr,
                "Truncated certificate did not fail the expected coverage check.")
        report["checks"]["Deliberately incomplete separator list"] = {"rejected": True}
        print("PASS  Deliberately incomplete separator list rejected", flush=True)

    if args.receipt:
        with args.receipt.open("x", encoding="utf-8") as f:
            json.dump(report, f, indent=2, ensure_ascii=False)
            f.write("\n")
    print("Fixed-state result: minimum 9 Bob settings, including arbitrary finite POVMs.")


if __name__ == "__main__":
    main()
