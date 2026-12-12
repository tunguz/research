"""Replay the pair separators for the positive CKM sheet with exact integer tests."""

import gzip
from itertools import combinations
import json
from fractions import Fraction
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "round14/residual_witness"))
import geometry
from pair_certificates import verify_dual
from supports import state, quantized

POINT = tuple(map(Fraction, ("9/25", "11/50", "8/25", "1/32")))


def geometry_data():
    mesh, table, _ = geometry.table(Fraction(0), POINT)
    center = quantized(state({"diagonal_weights": [1, 1, 1]}))
    return mesh, table, center


def packed(H):
    return H[:3] + [2*v for v in H[3:]]


def main():
    bank = json.loads(gzip.decompress((HERE / "bank.json.gz").read_bytes()))
    if bank["sign"] != 1 or tuple(map(Fraction, bank["half_angles"])) != POINT:
        raise ValueError("expected the specified positive-sheet point")
    mesh, table, center = geometry_data()
    edges = {}
    for a, b, H in bank["pairs"]:
        if not (type(a) is int and type(b) is int and 0 <= a < b < 729):
            raise ValueError("bad word labels")
        verify_dual(table, center, mesh, a, b, packed(H))
        edges[a, b] = H
    for clique in bank["cliques"]:
        if len(set(clique)) != len(clique) or len(clique) < 8:
            raise ValueError("bad clique labels")
        if any(tuple(sorted(e)) not in edges for e in combinations(clique, 2)):
            raise ValueError("clique edge missing")
    ball_clique = [135, 441, 353, 265, 331, 698, 700, 309]
    for a, b in combinations(sorted(ball_clique), 2):
        H = edges[a, b]
        trace = sum(H[:3])
        # Nine times the squared norm of the traceless part of H.
        norm_squared = 9 * (sum(x*x for x in H[:3]) + 2*sum(x*x for x in H[3:])) - 3*trace*trace
        if trace >= 0 or (50_000*trace)**2 <= 4_211**2 * norm_squared:
            raise ValueError("failed Frobenius ball margin")
    if not bank["cliques"]:
        raise ValueError("missing clique")
    print(f"{len(bank['pairs'])} verified pair separators, {len(edges)} distinct edges,"
          f" {len(bank['cliques'])} checked cliques, largest {max(map(len,bank['cliques']))}")


if __name__ == "__main__":
    main()
