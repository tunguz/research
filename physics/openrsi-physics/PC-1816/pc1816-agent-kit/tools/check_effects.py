#!/usr/bin/env python3
"""Verify POVM effects in Q(i sqrt(3)) for the fixed Cabello state and Alice settings."""
import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import sys

PROJECTIVE = Path(__file__).resolve().parents[1] / "projective"
sys.path.insert(0, str(PROJECTIVE))
import verify as geometry

ZERO, ONE = (0, 0), (1, 0)


def rational(x):
    if type(x) not in (str, int):
        raise ValueError("Use integers or rational strings.")
    return Fraction(x)


def scalar(x):
    if isinstance(x, list) and len(x) == 2:
        return tuple(rational(c) for c in x)
    return rational(x), 0


def plus(z, w):
    return z[0] + w[0], z[1] + w[1]


def minus(z, w):
    return z[0] - w[0], z[1] - w[1]


def times(z, w):
    return z[0]*w[0] - 3*z[1]*w[1], z[0]*w[1] + z[1]*w[0]


def conj(z):
    return z[0], -z[1]


def add_many(terms):
    a, b = 0, 0
    for c, d in terms:
        a += c
        b += d
    return a, b


def det2(a, b, c, d):
    return minus(times(a, d), times(b, c))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def validate_effect(raw):
    require(isinstance(raw, list) and len(raw) == 3 and
            all(isinstance(row, list) and len(row) == 3 for row in raw),
            "Each effect must be a 3-by-3 matrix.")
    m = [[scalar(x) for x in row] for row in raw]
    for i in range(3):
        for j in range(3):
            require(m[i][j] == conj(m[j][i]), "An effect is not Hermitian.")
    principal = [m[i][i] for i in range(3)]
    for i, j in combinations(range(3), 2):
        principal.append(det2(m[i][i], m[i][j], m[j][i], m[j][j]))
    # Cofactor expansion across the first row, with cyclic minor columns.
    determinant = add_many(times(m[0][j], det2(m[1][(j+1)%3], m[1][(j+2)%3],
                                                m[2][(j+1)%3], m[2][(j+2)%3]))
                           for j in range(3))
    principal.append(determinant)
    require(all(y == 0 and x >= 0 for x,y in principal), "An effect is not positive semidefinite.")
    require(any(m[i][i] != ZERO for i in range(3)), "Remove zero effects.")
    return m


def annihilates(matrix, ray):
    return all(add_many(times(x, y) for x, y in zip(row, ray)) == ZERO for row in matrix)


def projector(ray):
    norm = sum(a*a + 3*b*b for a,b in ray)
    def entry(x, y):
        a,b = times(x, conj(y))
        return [str(Fraction(a, norm)), str(Fraction(b, norm))]
    return [[entry(x, y) for y in ray] for x in ray]


def check(bob, alice):
    require(isinstance(bob, list) and len(bob) > 0, "Supply at least one Bob measurement.")
    words = list(product(range(3), repeat=5))
    alice_rays = set().union(*alice)
    survivors = {w: [] for w in words}
    excluded_counts = []
    for measurement in bob:
        require(isinstance(measurement, list) and measurement, "Empty measurement.")
        mats = [validate_effect(m) for m in measurement]
        for i in range(3):
            for j in range(3):
                require(add_many(m[i][j] for m in mats) == (ONE if i == j else ZERO),
                        "Bob effects must sum to the identity for each setting.")
        kills = [{v for v in alice_rays if annihilates(m, v)} for m in mats]
        excluded = 0
        for word in words:
            steered = {basis[j] for basis, j in zip(alice, word)}
            surviving_output = next((b for b, hit in enumerate(kills) if hit.isdisjoint(steered)), None)
            if surviving_output is None:
                excluded += 1
                survivors.pop(word, None)
            elif word in survivors:
                survivors[word].append(surviving_output)
        excluded_counts.append(excluded)
    first = next(iter(survivors), None)
    return {"bob_settings": len(bob), "alice_settings": len(alice),
            "killed_per_setting": excluded_counts, "words_total": len(words),
            "classical_assignments_surviving": len(survivors),
            "quantum_perfect_classically_imperfect": not survivors,
            "fixed_game_with_at_most_eight": not survivors and len(bob) <= 8,
            "classical_example_zero_based": None if first is None else
                {"alice": list(first), "bob": survivors[first]}}


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled for the pinned geometry checks.")
    p = argparse.ArgumentParser(description=__doc__)
    source = p.add_mutually_exclusive_group(required=True)
    source.add_argument("--effects", type=Path, help='JSON {"bob": [[matrix,...], ...]}')
    source.add_argument("--control", action="store_true", help="run the nine original projective settings")
    source.add_argument("--write-control", type=Path, help="write equivalent matrix JSON to a new file")
    p.add_argument("--max-settings", type=int, help="require a perfect game with at most this many Bob settings")
    a = p.parse_args()
    alice, original = geometry.read_game(PROJECTIVE / "control-game.json")
    if a.effects:
        bob = json.loads(a.effects.read_text())["bob"]
    else:
        bob = [[projector(v) for v in basis] for basis in original]
    if a.write_control:
        with a.write_control.open("x", encoding="utf-8") as file:
            json.dump({"bob": bob}, file)
        return 0
    result = check(bob, alice)
    print(json.dumps(result, indent=2))
    if a.max_settings is not None and len(bob) > a.max_settings:
        return 1
    return 0 if result["quantum_perfect_classically_imperfect"] else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, TypeError, KeyError, ZeroDivisionError, OSError) as exc:
        sys.exit(f"Input failed validation: {exc}")
