#!/usr/bin/env python3
"""Generate incidence-screened proposals.  See README.md for status semantics."""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
from time import monotonic

from incidence import Incidence, base


def collect(mask, variable, *, steps=500, seconds=60, batch=64, target=8,
            gram=True, lex=True, useful=True, fixed_counts=False, eager=False):
    start = monotonic()
    master = Incidence(mask, variable, gram, lex, useful, fixed_counts)
    records = []
    profiles = Counter()
    totals = Counter(rank=0, gram=0, word=0)
    status = "iteration limit"
    try:
        if eager:
            if max(map(len, master.A + master.B)) > 4:
                raise ValueError("use --eager with at most four slots, or use lazy word separation")
            master.all_words()
        turns = 0
        while turns < steps:
            left = seconds - (monotonic() - start)
            if left <= 0:
                status = "time limit"
                break
            feasible = master.solve(left)
            if feasible is None:
                status = "SAT interrupted"
                break
            if not feasible:
                status = "screen exhausted by SAT"
                break
            turns += 1
            support = master.decode()
            describe = ",".join(map(str, support["alice"])) + "/" + ",".join(map(str, support["bob"]))
            profiles[describe] += 1
            conflicts = master.conflicts(batch)
            totals.update(conflicts)
            if conflicts:
                continue
            records.append({"turn": turns, "mask": support, "representatives": master.representatives()})
            # Each record remains open until the separate theory step.
            master.block()
            if len(records) >= target:
                status = "sample collected"
                break
        return dict(settings=[len(mask["alice"]), len(mask["bob"])],
                    schema=mask if not variable else None, cap=mask["alice"][0] if variable else None,
                    options=dict(steps=steps, seconds=seconds, batch=batch, target=target, gram=gram,
                                 lex=lex, useful=useful, fixed_counts=fixed_counts, eager=eager),
                    status=status, turns=turns, seconds=round(monotonic()-start,3), profiles=dict(profiles),
                    conflicts=dict(totals), clauses=dict(master.counts), records=records)
    finally:
        master.cnf.delete()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--shape", nargs=2, type=int, metavar=("M","N"))
    mode.add_argument("--mask", type=Path, help="fixed active rank-one profile, Round 43 format")
    parser.add_argument("--cap", type=int, default=9)
    parser.add_argument("--fixed-counts", action="store_true",
                        help="each setting has exactly cap independent effects, in shape mode")
    parser.add_argument("--steps", type=int, default=500)
    parser.add_argument("--seconds", type=float, default=60)
    parser.add_argument("--batch", type=int, default=64)
    parser.add_argument("--target", type=int, default=8)
    parser.add_argument("--eager", action="store_true", help="add word clauses upfront, small profiles only")
    parser.add_argument("--lazy-gram", action="store_true")
    parser.add_argument("--no-lex", action="store_true")
    parser.add_argument("--keep-unused", action="store_true")
    parser.add_argument("--save", type=Path)
    args = parser.parse_args()
    if min(args.steps,args.batch,args.target,args.seconds) <= 0:
        parser.error("budgets and target must be positive")
    if args.mask and (args.fixed_counts or args.cap != 9):
        parser.error("mask fixes the profile")
    mask = base.template(*args.shape, args.cap) if args.shape else json.loads(args.mask.read_text())
    result = collect(mask, bool(args.shape), steps=args.steps, seconds=args.seconds, batch=args.batch,
                     target=args.target, gram=not args.lazy_gram, lex=not args.no_lex,
                     useful=not args.keep_unused, fixed_counts=args.fixed_counts, eager=args.eager)
    report = json.dumps(result,indent=2)+"\n"
    if args.save:
        args.save.write_text(report)
        print(args.save, result["status"], result["turns"], "turns,", len(result["records"]),
              "survivors,", result["seconds"], "seconds")
    else:
        print(report,end="")


if __name__=="__main__":
    main()
