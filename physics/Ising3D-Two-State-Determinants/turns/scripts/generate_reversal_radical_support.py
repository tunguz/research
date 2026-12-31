#!/usr/bin/env python3
"""Emit or check Lean support proofs for the nonzero reversal chart.

Run after generate_reversal_radical_data.py has produced the grid evaluations.
Each proof uses the explicit cofactor integers in its corresponding evaluation.
"""

import argparse
from pathlib import Path

DIRECTORY = Path(__file__).resolve().parents[1] / "Turns"
STEPS = ("12", "13", "22", "23", "32", "41", "42", "51", "52", "62")


def render(step: str) -> str:
    return f"""import Turns.ReversalPolesRadVerify
import Turns.ReversalPolesRadRect
import Turns.ReversalPolesRadEval{step}

/-! The packed multipliers for generator {step[0]}, reduction {step[1]}, are actual polynomials. -/
namespace Turns.Reversal.Poles.Rad.Grid

set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem witness{step} : Realized co{step} := by
  have h : co{step}.all (Fast.support box 30 24) = true := by decide +kernel
  exact fun s hs => Fast.witness (List.all_eq_true.mp h s hs)

end Turns.Reversal.Poles.Rad.Grid
"""


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="compare with the checked-in modules without writing files")
    args = parser.parse_args()
    found = {p.stem[-2:] for p in DIRECTORY.glob("ReversalPolesRadEval[1-6][1-3].lean")}
    if found != set(STEPS):
        raise SystemExit(f"Expected evaluation steps {STEPS}, found {sorted(found)}")
    for step in STEPS:
        path = DIRECTORY / f"ReversalPolesRadSupport{step}.lean"
        data = render(step).encode("utf-8")
        if args.check:
            if not path.exists() or path.read_bytes() != data:
                raise SystemExit(f"Missing or stale proof module {path}")
        else:
            path.write_bytes(data)
    print(f"{'Checked' if args.check else 'Generated'} {len(STEPS)} support proof modules.")


if __name__ == "__main__":
    main()
