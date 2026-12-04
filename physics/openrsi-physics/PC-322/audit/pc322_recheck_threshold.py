"""Optional audit of the above-budget Case 3 statement in the original proof.

Keep pc322_recheck_sat.py beside this file. Supply the directory containing
verify_all.py. Both scripts use python-sat==1.9.dev25.
"""
from itertools import combinations
from pathlib import Path
import sys

from pysat.solvers import Glucose3, Minicard
from pc322_recheck_sat import anchor_representatives, read_certificate


def dot(p, q):
    return sum(x * y for x, y in zip(p, q))


def cross(p, q):
    return (p[1]*q[2] - p[2]*q[1], p[2]*q[0] - p[0]*q[2],
            p[0]*q[1] - p[1]*q[0])


def discriminant(p, q, r):
    axis = (1, 0, 0) if p[1] or p[2] else (0, 1, 0)
    b1 = cross(p, axis)
    b2 = cross(p, b1)
    A = dot(q, r)*dot(b1, b1) - dot(q, b1)*dot(r, b1)
    B = 2*dot(q, r)*dot(b1, b2) - dot(q, b1)*dot(r, b2) - dot(q, b2)*dot(r, b1)
    C = dot(q, r)*dot(b2, b2) - dot(q, b2)*dot(r, b2)
    return B*B - 4*A*C


def main(root):
    lib = read_certificate(root / "certificates" / "case3-alphabet-cuts.json")
    alphabet = list(map(tuple, lib["alphabet"]))
    all_indices = set(range(49))
    edges = {pair for pair in combinations(range(49), 2)
             if dot(*(alphabet[i] for i in pair)) == 0}
    triples = [tri for tri in combinations(range(49), 3)
               if all(e in edges for e in combinations(tri, 2))]
    entries = [(frozenset(cut), frozenset(ones)) for cut, ones in lib["cuts"]]
    counts = {28: 0, 29: 0}
    for K in sorted(anchor_representatives(alphabet)):
        anchors = set(K)
        free = all_indices - anchors
        cuts = {c for c, ones in entries if anchors.isdisjoint(c) and anchors - ones}
        for k in (28, 29):
            with Minicard(bootstrap_with=[[i + 1 for i in c] for c in cuts]) as sel:
                sel.add_atmost([i + 1 for i in free], k - 3)
                while sel.solve():
                    selected = {i - 1 for i in sel.get_model() if i > 0} & free
                    # Block exactly this selection to enumerate all survivors.
                    sel.add_clause([-(i + 1) if i in selected else i + 1 for i in free])
                    S = selected | anchors
                    clauses = [[-1-i, -1-j] for i, j in edges if {i,j} <= S]
                    clauses += [[i + 1 for i in tri] for tri in triples if set(tri) <= S]
                    clauses.append([-1-i for i in anchors])
                    with Glucose3(bootstrap_with=clauses) as color:
                        colorable = color.solve()
                    anc = tuple(alphabet[i] for i in K)
                    disc = discriminant(*anc)
                    print(f"alphabet budget {k}, anchors {anc}, "
                          f"colorable={colorable}, discriminant={disc}")
                    if colorable or disc >= 0:
                        raise ValueError("Inconsistent threshold census")
                    counts[k] += 1
    print("Numbers of hitting sets at alphabet budgets 28 and 29:", counts[28], counts[29])
    if counts != {28: 0, 29: 7}:
        raise ValueError("Unexpected threshold counts")
    print("All seven surviving selections are Boolean obstructions with unrealizable anchors.")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
