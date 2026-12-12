"""Constructive signed-Fourier branch and exact witness replay. No SAT/SMT."""
import argparse
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path

from controls.verify import (check_decompositions, inner, mul, norm, require,
                             Z, U, W, W2)
from support import classical, validate


def line(u, v):
    def minor(i, j):
        a, b = mul(u[i], v[j])
        c, d = mul(u[j], v[i])
        return a-c, d-b   # conjugated cross product
    return tuple(minor((k+1) % 3, (k+2) % 3) for k in range(3))


def encode(side):
    return [[[[p.numerator, p.denominator], list(v)] for p, v in setting] for setting in side]


def replay(mask, witness):
    """Recompute the entire support and check every input and every Alice word."""
    validate(mask)
    def side(key):
        return [[(F(*p), v) for p, v in setting] for setting in witness[key]]
    support, _ = check_decompositions(side("alice"), side("bob"))
    require(all(mask[key] == support[key] for key in ("alice", "bob")), "profile mismatch")
    require(all(pin in ("?", value) for r, s in zip(mask["rows"], support["rows"])
                for pin, value in zip(r, s)), "wrong support")
    require(classical(support) is None, "classical strategy")
    return support


def reconstruct(mask):
    """Try the signed Fourier Alice frame and recover Bob from incidences.

    This sufficient construction can miss a solution. Never use failure as a veto.
    """
    validate(mask)
    if mask["alice"] != [3]*5 or len(mask["bob"]) < 9 or set(mask["bob"]) != {3}:
        return None
    axes = [[U if i == j else Z for i in range(3)] for j in range(3)]
    phases = [U, W, W2]
    # One representative of the dephased unitary in the rigidity proof,
    # in physical Alice convention. Bob directions and support are unknown.
    frames = [axes]
    for flip in (None, 2, 1, 0):
        frames.append([[tuple((-1 if k == flip else 1)*a for a in
                              phases[(-k*r) % 3]) for k in range(3)] for r in (1, 0, 2)])
    alice = [[(F(1, norm(v)), v) for v in frame] for frame in frames]
    vectors = [v for frame in frames for v in frame]
    cols = []
    for s in zip(*mask["rows"]):
        annihilated = [u for u, z in zip(vectors, s) if z == "0"]
        b = next((w for u, v in combinations(annihilated, 2)
                  for w in [line(u, v)] if norm(w)), None)
        if b is None or any(z != "?" and (inner(u, b) == Z) != (z == "0")
                            for u, z in zip(vectors, s)):
            return None
        cols.append((F(1, 3*norm(b)), b))
    bob = [cols[j:j+3] for j in range(0, len(cols), 3)]
    if any(inner(v, w) != Z for setting in bob for (_, v), (_, w) in combinations(setting, 2)):
        return None
    witness = dict(alice=encode(alice), bob=encode(bob))
    from controls.verify import support
    if classical(support(alice, bob)) is not None:
        return None
    return dict(status="certified-witness", method="signed Fourier and line intersections",
                candidate=replay(mask, witness), witness=witness)


def verify():
    ref = json.loads((Path(__file__).parent / "controls/cabello.json").read_text())
    zeros = dict(ref, rows=[r.replace("1", "?") for r in ref["rows"]])
    require(sum(s.count("0") for s in zeros["rows"]) == 72, "incorrect pin count")
    hit = reconstruct(zeros)
    require(hit and hit["candidate"] == ref, "reconstruction failed")
    # Repeat with Bob inputs reversed and different cyclic relabelings.
    order = [3*j+(k+j) % 3 for j, k in product(reversed(range(9)), range(3))]
    def reorder(mask):
        return dict(mask, rows=["".join(s[j] for j in order) for s in mask["rows"]])
    require(reconstruct(reorder(zeros))["candidate"] == reorder(ref), "label failure")
    damaged = json.loads(json.dumps(hit["witness"]))
    damaged["bob"][0][0][0][0] *= 2
    try:
        replay(zeros, damaged)
    except ValueError:
        pass
    else:
        raise ValueError("damaged Bob weight accepted")
    print("PASS reconstructed 27 conditional rays from 72 labelled zeros and signed Fourier Alice")
    print("PASS all 405 entries, relabelled Bob, rejected a damaged weight")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", nargs=2, metavar=("MASK", "RESULT"), type=Path)
    args = p.parse_args()
    if args.check:
        mask, report = [json.loads(path.read_text()) for path in args.check]
        if report.get("zeros_only"):
            mask["rows"] = [r.replace("1", "?") for r in mask["rows"]]
        result = replay(mask, report["witness"])
        require(result == report["candidate"], "reported support differs")
        print("PASS exact witness")
    else:
        verify()
