#!/usr/bin/env python3
"""Search for a quantum support defeating every deterministic pair of responses."""
import argparse
import json
from pathlib import Path

from support import search, template


def rules(mask, *, refined=True):
    from bench.verify import veto
    from controls.rigidity import matches
    from seven import match
    hit = veto(mask)
    if hit:
        return dict(rule="positive-loss", certificate=hit[0], loss_sum=str(hit[1]))
    if matches(mask):
        return dict(rule="six-anchor rigidity")
    chosen = match(mask)
    if chosen:
        return dict(rule="seven-anchor planes", anchors=chosen)
    if not refined:
        return None
    if matches(mask, active=True):
        return dict(rule="six-anchor rigidity, active triples")
    chosen = match(mask, active=True)
    if chosen:
        return dict(rule="seven-anchor planes, active triples", anchors=chosen)
    return None


def run(mask, *, variable=False, directions=None, screen=False, use_rules=True, **kwargs):
    if use_rules and not variable and directions is None and not screen:
        from reconstruct import reconstruct
        hit = reconstruct(mask)
        if hit:
            return hit
    return search(mask, variable=variable, directions=directions, screen=screen,
                  veto=rules if use_rules else None, **kwargs)


def grouped(mask, *, theory_ms=3000, use_rules=True):
    """Full grouped game mode, without any active-triple-only deductions."""
    from coarse import check, validate
    validate(mask)
    if use_rules:
        proof = rules(mask, refined=False)
        if proof:
            return dict(status="certified-veto", proof=proof)
        if mask["alice"] == [3]*5 and mask["bob"] == [3]*9:
            from reconstruct import reconstruct
            hit = reconstruct(mask)
            if hit:
                return hit
    answer = check(mask, timeout_ms=theory_ms, game=True)
    return dict(status="solver-"+answer if answer != "unknown" else "unknown")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--mask", type=Path, help="JSON fixed refined profile, entries from 01?")
    mode.add_argument("--shape", nargs=2, type=int, metavar=("M","N"),
                      help="all reduced profiles with M and N settings")
    p.add_argument("--cap", type=int, help="per-setting maximum for --shape, default 9")
    p.add_argument("--zeros-only", action="store_true", help="replace literal 1 by ? in the mask")
    p.add_argument("--coarse", action="store_true", help="original labelled POVMs, using --theory-ms")
    p.add_argument("--directions", type=Path, help="pin the two frames in the realization check")
    p.add_argument("--screen", action="store_true", help="stop before the realization check")
    p.add_argument("--no-rules", action="store_true", help="omit constructive, analytic and loss rules")
    p.add_argument("--steps", type=int, default=100, help="max proposals, 0 unlimited")
    p.add_argument("--seconds", type=float, default=30, help="soft total budget, 0 unlimited")
    p.add_argument("--theory-ms", type=int, default=3000, help="per real check, 0 no extra limit")
    p.add_argument("--pair-cuts", action="store_true", help="use shared-ray clauses instead of individual rank minors")
    p.add_argument("--batch", type=int, default=64, help="max cuts per family per proposal")
    p.add_argument("--save", type=Path, help="write result JSON including any returned candidate")
    args = p.parse_args()
    if args.coarse and (args.shape or args.directions or args.screen):
        p.error("--coarse takes a mask without --directions or --screen")
    if args.mask and args.cap is not None:
        p.error("--cap applies to --shape only")
    if args.shape and (args.zeros_only or args.directions):
        p.error("--zeros-only and --directions require --mask")
    if args.directions and args.screen:
        p.error("--screen skips checking directions")
    try:
        if args.mask:
            mask = json.loads(args.mask.read_text())
            if args.zeros_only:
                mask["rows"] = [r.replace("1", "?") for r in mask["rows"]]
        else:
            mask = template(*args.shape, cap=args.cap if args.cap is not None else 9)
        directions = json.loads(args.directions.read_text()) if args.directions else None
        if args.directions and not isinstance(directions, dict):
            raise ValueError("expected an object with both lists of directions")
        if args.coarse:
            result = grouped(mask, theory_ms=args.theory_ms, use_rules=not args.no_rules)
            result["coarse"] = True
        else:
            result = run(mask, variable=bool(args.shape), seconds=args.seconds,
                         steps=args.steps, batch=args.batch, theory_ms=args.theory_ms, pairs=args.pair_cuts,
                         directions=directions, screen=args.screen, use_rules=not args.no_rules)
        if args.shape:
            result["shape"] = args.shape
            result["cap"] = mask["alice"][0]
        else:
            result["mask"] = str(args.mask)
            result["zeros_only"] = args.zeros_only
        report = json.dumps(result, indent=2)
        print(report)
        if args.save:
            args.save.write_text(report + "\n")
    except (KeyError, TypeError, ValueError, OSError, ImportError) as e:
        p.error(str(e))


if __name__ == "__main__":
    main()
