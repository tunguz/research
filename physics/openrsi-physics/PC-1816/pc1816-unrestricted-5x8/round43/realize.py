#!/usr/bin/env python3
"""Qutrit common-marginal feasibility. See REALIZE.md for scope and gauges."""
import argparse
import json
from itertools import combinations
from pathlib import Path

import z3


I = range(3)
Z = (0, 0)
IDENTITY = (1, 1, 1, 0, 0, 0, 0, 0, 0)


def validate(mask):
    if not isinstance(mask, dict):
        raise ValueError("expected a mask object")
    for side in ("alice", "bob"):
        sizes = mask.get(side)
        if not isinstance(sizes, list) or not sizes or any(
                type(k) is not int or k < 3 for k in sizes):
            raise ValueError(f"{side} must list active slot counts, all >= 3")
    rows = mask.get("rows")
    if not isinstance(rows, list) or len(rows) != sum(mask["alice"]) or any(
            not isinstance(row, str) or len(row) != sum(mask["bob"])
            or set(row) - set("01?") for row in rows):
        raise ValueError("rows must be a totalAlice x totalBob array of 01? strings")


def outer_entry(v, w, q):
    # (a + i sqrt(q) b) conjugate(c + i sqrt(q) d)
    (a, b), (c, d) = v, w
    return a*c + q*b*d, b*c - a*d


def overlap(v, w, q):
    terms = [outer_entry(a, b, q) for a, b in zip(v, w)]
    return tuple(sum(parts) for parts in zip(*terms))


def gram(rays, q=1):
    """Sum of weighted column projectors, in Hermitian coordinates."""
    out = []
    for i, j in [(k, k) for k in I] + list(combinations(I, 2)):
        t = [(p, outer_entry(v[i], v[j], q)) for p, v in rays]
        out.append(sum(p*re for p, (re, im) in t))
        if i != j:
            out.append(sum(p*im for p, (re, im) in t))
    return tuple(out)


def spans(rays):
    # Pinned rays in Q(i sqrt(3)). Sum vv* > 0 iff its determinant is positive.
    a, b, c, x, y, z, t, u, v = gram(rays, 3)
    det = (a*b*c - a*(u*u + 3*v*v) - b*(z*z + 3*t*t) - c*(x*x + 3*y*y)
           + 2*((x*u - 3*y*v)*z + 3*(x*v + y*u)*t))
    return det > 0


def pinned_frames(s, mask, directions):
    out = {}
    if not isinstance(directions, dict):
        raise ValueError("directions must be an object")
    for key in ("alice", "bob"):
        side = directions.get(key)
        if not isinstance(side, list) or len(side) != len(mask[key]):
            raise ValueError(f"{key} pinned setting counts disagree")
        out[key] = []
        for x, (setting, size) in enumerate(zip(side, mask[key])):
            if not isinstance(setting, list) or len(setting) != size:
                raise ValueError(f"{key} pinned slot counts disagree")
            frame = []
            for j, ray in enumerate(setting):
                if not isinstance(ray, list) or len(ray) != 3 or any(
                        not isinstance(z, list) or len(z) != 2 or
                        any(type(k) is not int for k in z) for z in ray):
                    raise ValueError("directions require three integer pairs per ray")
                p = z3.Real(f"w_{key}_{x}_{j}")
                s.add(p > 0, overlap(ray, ray, 3)[0] > 0)
                frame.append((p, ray))
            s.add(spans([(1, v) for _, v in frame]))
            out[key].append(frame)
    return out["alice"], out["bob"]


def pinned_support(mask, directions):
    """Derive the Boolean entries before enumerating support candidates."""
    validate(mask)
    alice, bob = pinned_frames(z3.SolverFor("QF_LRA"), mask, directions)
    return [[overlap(u, v, 3) != Z for g in bob for _, v in g]
            for f in alice for _, u in f]


def free_frames(s, mask):
    def vector(name, pattern, pivot):
        v = []
        for i, entry in enumerate(pattern):
            if entry == "0":
                v.append(Z)
                continue
            re = z3.Real(f"{name}_{i}_r")
            if i == pivot:
                s.add(re > 0 if entry == "1" else re >= 0)
                v.append((re, 0))
            else:
                v.append((re, z3.Real(f"{name}_{i}_i")))
        s.add(overlap(v, v, 1)[0] > 0)
        return 1, v

    # Fix an entire Alice triple if available. Otherwise QR the first three
    # columns, including the case of vanishing diagonal entries.
    anchor = mask["alice"].index(3) if 3 in mask["alice"] else None
    alice = []
    for x, n in enumerate(mask["alice"]):
        frame = []
        for u in range(n):
            if x == anchor:
                frame.append((1, [(int(i == u), 0) for i in I]))
            elif anchor is None and x == 0 and u < 3:
                frame.append(vector(f"a{x}_{u}", "?"*(u+1) + "0"*(2-u), u))
            else:
                frame.append(vector(f"a{x}_{u}", "???", 0))
        alice.append(frame)

    axes = []
    if anchor is not None:
        offset = sum(mask["alice"][:anchor])
        axes = mask["rows"][offset:offset+3]
    bob = []
    j = 0
    for y, n in enumerate(mask["bob"]):
        frame = []
        for v in range(n):
            pattern = "".join(row[j] for row in axes) or "???"
            pivot = pattern.find("1") if "1" in pattern else pattern.find("?")
            frame.append(vector(f"b{y}_{v}", pattern, pivot))
            j += 1
        bob.append(frame)
    return alice, bob


def build(mask, directions=None):
    """Return solver and logic for one fixed support mask, possibly partial."""
    validate(mask)
    pinned = directions is not None
    logic = "QF_LRA" if pinned else "QF_NRA"
    s = z3.SolverFor(logic)
    if pinned:
        alice, bob = pinned_frames(s, mask, directions)
        g = gram(bob[0], 3)
        q = 3
    else:
        alice, bob = free_frames(s, mask)
        # G = L L*, L lower triangular with strictly positive real diagonal.
        chol = []
        for j in I:
            d = z3.Real(f"d{j}")
            s.add(d > 0)
            col = [Z]*j + [(d, 0)]
            for i in range(j+1, 3):
                col.append((z3.Real(f"l{i}{j}_r"), z3.Real(f"l{i}{j}_i")))
            chol.append((1, col))
        g = gram(chol)
        q = 1

    s.add(sum(g[:3]) == 1)
    for frames, target in ((alice, IDENTITY), (bob, g)):
        for frame in frames:
            for a, b in zip(gram(frame, q), target):
                s.add(a == b)

    a_rays = [v for frame in alice for _, v in frame]
    b_rays = [v for frame in bob for _, v in frame]
    for row, a in zip(mask["rows"], a_rays):
        for entry, b in zip(row, b_rays):
            if entry == "?":
                continue
            re, im = overlap(a, b, q)
            if entry == "0":
                s.add(re == 0, im == 0)
            else:
                s.add(z3.Or(re != 0, im != 0))
    return s, logic


def run(s, timeout_ms):
    if type(timeout_ms) is not int or timeout_ms < 0:
        raise ValueError("timeout_ms must be a nonnegative integer")
    s.set(timeout=timeout_ms)
    return str(s.check())


def check(mask, timeout_ms=5000, directions=None):
    """Return sat, unsat or unknown. No classical predicate is imposed here."""
    s, _ = build(mask, directions)
    return run(s, timeout_ms)


def smt2(s, logic):
    return f"(set-logic {logic})\n{s.sexpr()}\n(check-sat)\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mask", type=Path)
    parser.add_argument("--directions", type=Path,
                        help="fix all ray directions in Q(i sqrt(3)), leave weights free")
    parser.add_argument("--smt2", type=Path, help="write standalone SMT-LIB formula")
    parser.add_argument("--export-only", action="store_true")
    parser.add_argument("--timeout-ms", type=int, default=5000,
                        help="limit for solver.check(), 0 for no limit")
    args = parser.parse_args()
    if args.export_only and not args.smt2:
        parser.error("--export-only needs --smt2")
    try:
        mask = json.loads(args.mask.read_text())
        dirs = json.loads(args.directions.read_text()) if args.directions else None
        if args.directions and dirs is None:
            raise ValueError("null direction list")
        s, logic = build(mask, dirs)
        if args.smt2:
            args.smt2.write_text(smt2(s, logic))
        if not args.export_only:
            result = run(s, args.timeout_ms)
            print(result)
            if result == "unknown":
                print(s.reason_unknown())
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
