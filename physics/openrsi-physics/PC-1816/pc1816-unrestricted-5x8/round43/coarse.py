#!/usr/bin/env python3
"""Qutrit feasibility with original outcome labels, arbitrary effects and state."""
import argparse
import json
from itertools import accumulate, product
from math import prod
from pathlib import Path
from time import monotonic

import z3
from realize import gram, overlap, IDENTITY, Z, smt2


def blocks(counts):
    return [range(end-n, end) for n, end in zip(counts, accumulate(counts))]


def validate(mask):
    if not isinstance(mask, dict):
        raise ValueError("expected mask object")
    for key in ("alice", "bob"):
        s = mask.get(key)
        if not isinstance(s, list) or not s or any(type(n) is not int or n < 1 for n in s):
            raise ValueError("each profile needs one or more positive outcome counts")
    rows = mask.get("rows")
    if (not isinstance(rows, list) or len(rows) != sum(mask["alice"]) or any(
            not isinstance(r, str) or len(r) != sum(mask["bob"]) or set(r)-set("01?")
            for r in rows)):
        raise ValueError("rows must be a totalAlice x totalBob array of 01? strings")


def factor(s, name, identity=False):
    # Every PSD matrix has a lower triangular square root factor, even if
    # singular. No column is required to be active.
    cols = []
    for j in range(3):
        if identity:
            cols.append([(int(i == j), 0) for i in range(3)])
            continue
        d = z3.Real(f"{name}_d{j}")
        s.add(d >= 0)
        col = [Z]*j + [(d, 0)]
        for i in range(j+1, 3):
            col.append((z3.Real(f"{name}_{i}{j}_r"), z3.Real(f"{name}_{i}{j}_i")))
        cols.append(col)
    return cols


def build(mask):
    """The base formula, support bits, Alice blocks, Bob blocks."""
    validate(mask)
    s = z3.SolverFor("QF_NRA")
    A, B = blocks(mask["alice"]), blocks(mask["bob"])
    a = [factor(s, f"a{i}", len(x) == 1) for x in A for i in x]
    b = [factor(s, f"b{j}") for y in B for j in y]

    def total(side, block):
        return gram([(1, v) for i in block for v in side[i]])

    g = total(b, B[0])
    s.add(sum(g[:3]) == 1)
    for side, groups, target in ((a, A, IDENTITY), (b, B[1:], g)):
        for block in groups:
            for u, v in zip(total(side, block), target):
                s.add(u == v)

    p = []
    for i, row in enumerate(mask["rows"]):
        bits = []
        for j, flag in enumerate(row):
            present = z3.Bool(f"p{i}_{j}") if flag == "?" else z3.BoolVal(flag == "1")
            terms = [v != 0 for u, w in product(a[i], b[j]) for v in overlap(u, w, 1)]
            s.add(present == z3.Or(*terms))
            bits.append(present)
        p.append(bits)

    # Exact redundant consequences of normalization and no signalling.
    for x, y in product(A, B):
        s.add(z3.Or([p[i][j] for i in x for j in y]))
    for table, groups in ((p, B), (zip(*p), A)):
        for row in table:
            active = [z3.Or([row[j] for j in block]) for block in groups]
            for bit in active[1:]:
                s.add(bit == active[0])
    return s, p, A, B


def orient(p, A, B):
    if prod(map(len, A)) <= prod(map(len, B)):
        return p, A, B
    return list(zip(*p)), B, A


def game_clauses(p, A, B):
    # For export, cover every word on the side with fewer deterministic answers.
    p, A, B = orient(p, A, B)
    for word in product(*A):
        yield z3.Or([z3.And([z3.Or([z3.Not(p[i][j]) for i in word])
                             for j in y]) for y in B])


def rectangle(model, p, A, B, deadline):
    p, A, B = orient(p, A, B)
    support = [sum(1 << j for j, bit in enumerate(row)
                   if z3.is_true(model.eval(bit, model_completion=True))) for row in p]
    groups = [sum(1 << j for j in y) for y in B]
    for word in product(*A):
        if deadline and monotonic() >= deadline:
            raise TimeoutError
        ok = -1
        for i in word:
            ok &= support[i]
        hits = [ok & group for group in groups]
        if all(hits):
            response = [(hit & -hit).bit_length()-1 for hit in hits]
            return [p[i][j] for i in word for j in response]
    return None


def solve(base, timeout_ms=5000, game=False):
    """Run the solver, sharing one soft budget across all rectangle cuts."""
    if type(timeout_ms) is not int or timeout_ms < 0:
        raise ValueError("timeout_ms must be a nonnegative integer")
    s, p, A, B = base
    deadline = monotonic() + timeout_ms/1000 if timeout_ms else None
    while True:
        if deadline:
            left = deadline - monotonic()
            if left <= 0:
                return "unknown"
            s.set(timeout=max(1, int(left*1000)))
        result = s.check()
        if result != z3.sat or not game:
            return str(result)
        try:
            cut = rectangle(s.model(), p, A, B, deadline)
        except TimeoutError:
            return "unknown"
        if cut is None:
            return "sat"
        s.add(z3.Or([z3.Not(t) for t in cut]))


def check(mask, timeout_ms=5000, game=False):
    return solve(build(mask), timeout_ms, game)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mask", type=Path)
    parser.add_argument("--game", action="store_true",
                        help="additionally forbid deterministic rectangles")
    parser.add_argument("--timeout-ms", type=int, default=5000)
    parser.add_argument("--smt2", type=Path)
    parser.add_argument("--export-only", action="store_true")
    args = parser.parse_args()
    if args.export_only and not args.smt2:
        parser.error("--export-only needs --smt2")
    try:
        base = build(json.loads(args.mask.read_text()))
        if args.smt2:
            s, p, A, B = base
            s.push()
            if args.game:
                for clause in game_clauses(p, A, B):
                    s.add(clause)
            args.smt2.write_text(smt2(s, "QF_NRA"))
            s.pop()
        if not args.export_only:
            print(solve(base, args.timeout_ms, args.game))
    except (ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
