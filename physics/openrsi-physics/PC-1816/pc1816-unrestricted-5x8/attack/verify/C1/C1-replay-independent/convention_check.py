#!/usr/bin/env python3
"""Side check on the index convention of the receipt's 5x9 library witness.

The archived code tests Alice-Bob zeros by Hermitian orthogonality, i.e. it
labels Alice by a = conj(phi). Physically (Phi_3) P(a,b) = |phi^T beta|^2/3.
Here: (1) is the receipt witness also a cover if Alice's indices are read as
the measured vectors phi themselves (bilinear test)? (2) with the bilinear
test, which shapes have covers and what is the first covering subset?
Reuses only indep_values.py from this folder (own code).

Usage: python -B convention_check.py OUT.json
"""
import json
import sys
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from indep_values import UNIT, library, min_cover, RECEIPT  # noqa: E402


def bil_zero(x, y):
    s0 = s1 = 0
    for a, b in zip(x, y):
        if a is not None and b is not None:
            u = UNIT[(a + b) % 6]
            s0 += u[0]
            s1 += u[1]
    return s0 == 0 and s1 == 0


def main(out):
    rays, orth, bases = library()
    n, nb = len(rays), len(bases)
    bil = [[bil_zero(rays[i], rays[j]) for j in range(n)] for i in range(n)]
    om66 = [sum(1 << (pos * nb + y) for y in range(nb) for pos in range(3)
                if bil[r][bases[y][pos]]) for r in range(n)]
    low = (1 << nb) - 1

    def clauses_of(alice):
        res = []
        for w in product(*[bases[x] for x in alice]):
            o = 0
            for r in w:
                o |= om66[r]
            ex = o & (o >> nb) & (o >> (2 * nb)) & low
            if not ex:
                return None
            res.append(ex)
        return res

    rec = json.loads(RECEIPT.read_text())["maximally_entangled_22_basis_library"]
    fc = rec["cases"][-1]["first_cover"]
    cl = clauses_of(tuple(fc["alice"]))
    bob = sum(1 << y for y in fc["bob"])
    literal_ok = cl is not None and all(c & bob for c in cl)
    # conjugation map on rays / bases
    conj_ray = {}
    for i, r in enumerate(rays):
        c = tuple(None if e is None else (-e) % 6 for e in r)
        k0 = next(e for e in c if e is not None)
        key = tuple(None if e is None else (e - k0) % 6 for e in c)
        conj_ray[i] = rays.index(key)
    conj_basis = [bases.index(tuple(sorted(conj_ray[r] for r in b))) for b in bases]
    cases = []
    for k, budget in [(1, 22), (2, 22), (3, 14), (4, 11), (5, 8), (6, 7), (5, 9)]:
        tried, first = 0, None
        for alice in combinations(range(nb), k):
            tried += 1
            c = clauses_of(alice)
            if c is None:
                continue
            sol = min_cover(c, budget)
            if sol is not None:
                first = {"alice": list(alice), "bob_set": sorted(sol)}
                break
        cases.append({"shape": [k, budget], "subsets_checked": tried, "first_cover": first})
    report = {"receipt_witness_cover_under_bilinear_reading": literal_ok,
              "conj_of_receipt_alice": sorted(conj_basis[x] for x in fc["alice"]),
              "conj_basis_map": conj_basis,
              "bilinear_cases": cases}
    Path(out).write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report["receipt_witness_cover_under_bilinear_reading"]),
          report["conj_of_receipt_alice"])
    for c in cases:
        print(c)


if __name__ == "__main__":
    main(sys.argv[1])
