#!/usr/bin/env python3
"""Replay the exact proofs of the variable-state PC-1816 restricted theorem."""
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PURITY = "certificates/purity-separators.json"
COMMON = "certificates/common-state.json"


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--receipt", type=Path, help="write structured results to a new file")
    arg = cli.parse_args()
    check(__debug__ and sys.version_info >= (3,9), "Use Python 3.9+ with assertions enabled.")
    if arg.receipt and arg.receipt.exists():
        cli.error("Choose a new receipt filename.")
    files = (ROOT/"SHA256SUMS").read_text().splitlines()
    for entry in files:
        digest, name = entry.split("  ", 1)
        check(sha256((ROOT/name).read_bytes()).hexdigest() == digest, f"SHA-256 mismatch: {name}")
    report = {"python":sys.version.split()[0], "manifest_files_verified":len(files), "checks":{}}

    def run(label, cmd, expected):
        p = subprocess.run([sys.executable,"-B",*cmd], cwd=ROOT, capture_output=True, text=True)
        check(p.returncode == 0, f"Failed {label}\n{p.stdout}\n{p.stderr}")
        r = json.loads(p.stdout)
        for key, value in expected.items():
            check(r.get(key) == value, f"{label}: unexpected {key}")
        report["checks"][label] = r
        print(f"PASS  {label}", flush=True)
        return r

    run("The nine-setting construction", ["projective/verify.py"],
        {"original_masks_cover_all_assignments":True, "assignments_unique_to_original":[8]*9})
    run("2,504-byte common-marginal certificate", ["verify_short.py"],
        {"singleton_word_cuts":36, "seed_mixtures":15, "distinct_derived_Hermitian_forms":1836,
         "max_private_words_per_setting_in_a_viable_game":8, "unseparated_type_intersections":161305})
    cap = run("Purity bound from all 36 single-word tests", ["check_purity_cap.py"],
              {"necessary_purity_at_most":"661/1800", "single_word_forms":36})
    run("Purity bound from the signed Fourier bases", ["independent/check_cap_from_coordinates.py","."],
        {"upper_bound":"661/1800","forms":36})
    ball = run("POVM capacity inside the purity bound",
               ["check_ball.py",".",PURITY,"6/19","--open"],
               {"closures":1026802, "purity_bound":"7/19", "max_private_per_measurement":8,
                "supplied_matrices":7199,"bound_inclusive":False})
    check(Fraction(cap["necessary_purity_at_most"]) < Fraction(ball["purity_bound"]),
          "The two purity bounds do not overlap strictly.")
    run("Word-first replay on the closed necessary purity range",
        ["independent/word_first.py",".",PURITY,cap["necessary_purity_at_most"]],
        {"max_private_words_per_Bob_POVM":8,"unseparated_type_intersections":309574})
    run("Direct common-marginal proof without a purity bound",
        ["independent/verify_common_state.py","--kit",".","--certificate",COMMON],
        {"singleton_cuts":48,"case_representatives":1554,
         "minimal_intersections_verified":219000, "arbitrary_shared_qutrit_state":True})
    report["result"] = {"five_by_eight_exists":False,
                        "minimum_bob_settings_over_states":9,
                        "attaining_state":"maximally entangled qutrit pair",
                        "scope":"Cabello's fixed Alice measurements; every two-qutrit state; arbitrary finite Bob POVMs"}
    if arg.receipt:
        with arg.receipt.open("x", encoding="utf-8") as f:
            json.dump(report, f, indent=2, ensure_ascii=False)
            f.write("\n")
    print("No 5-by-8 game with Cabello's five Alice settings for any shared qutrit state.")


if __name__ == "__main__":
    main()
