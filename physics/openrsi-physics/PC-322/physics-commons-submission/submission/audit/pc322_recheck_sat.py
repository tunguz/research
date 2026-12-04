"""Recheck the 609 cut-cover exclusions with MiniCard.

Run with Python 3.10+ and python-sat==1.9.dev25.
Pass the directory containing verify_all.py as the only argument.
The main offline replay checks the geometry and coloring of each cut.
This optional replay reads the certificate JSON without importing project code.
"""
from itertools import combinations, permutations, product
import json
from pathlib import Path
import platform
import sys

import pysat
from pysat.solvers import Minicard


def read_certificate(path):
    return json.loads(path.read_text(encoding="utf-8"))


def check_constraints(cuts, allowed_indices, budget, label):
    """Variable i+1 is true exactly when index i belongs to the hitting set."""
    allowed = set(allowed_indices)
    with Minicard() as solver:
        for cut in cuts:
            if not set(cut) <= allowed:
                raise ValueError(f"{label} includes a ray outside the free alphabet")
            solver.add_clause([i + 1 for i in cut])
        solver.add_atmost([i + 1 for i in sorted(allowed)], budget)
        if solver.solve():
            raise ValueError(f"A hitting set of size at most {budget} exists for {label}")


def normalize_sign(ray):
    if next(x for x in ray if x) > 0:
        return ray
    return tuple(-x for x in ray)


def anchor_representatives(alphabet):
    """Represent the 48 signed permutations by their actual action on indices."""
    index = {ray: i for i, ray in enumerate(alphabet)}
    actions = set()
    for perm in permutations(range(3)):
        for signs in product((-1, 1), repeat=3):
            action = []
            for ray in alphabet:
                image = tuple(s * ray[j] for s, j in zip(signs, perm))
                action.append(index[normalize_sign(image)])
            actions.add(tuple(action))

    def nonorthogonal(i, j):
        return sum(x * y for x, y in zip(alphabet[i], alphabet[j])) != 0

    reps = set()
    for triple in combinations(range(len(alphabet)), 3):
        if all(nonorthogonal(i, j) for i, j in combinations(triple, 2)):
            reps.add(min(tuple(sorted(g[i] for i in triple)) for g in actions))
    if len(actions) != 24 or len(reps) != 596:
        raise ValueError("Unexpected alphabet symmetries or anchor classes")
    return reps


def main(root):
    print(f"Python {platform.python_version()}, python-sat {pysat.__version__}, "
          "MiniCard native cardinality constraints")
    kit = root / "pc322-three-outsider-agent-kit"
    certs = root / "certificates"
    predecessor = read_certificate(kit / "soga-pc322" / "pair-30.json")
    cuts = [[i - 1 for i in row["exclude"]] for row in predecessor["cuts"]]
    check_constraints(cuts, range(51), 30, "predecessor")
    print("Predecessor at budget 30: UNSAT")

    hosts = [kit / "kochen-specker-three-outsiders" / f"host-{i}.json" for i in (1, 2)]
    hosts.extend(certs / f"case2-host-{i:02d}.json" for i in range(1, 11))
    for host in hosts:
        cuts = [cut for cut, _ in read_certificate(host)["cuts"]]
        check_constraints(cuts, range(49), 27, host.name)
    print("Both anchored and all ten mixed representatives at alphabet budget 27: 12 UNSAT")

    library = read_certificate(certs / "case3-alphabet-cuts.json")
    alphabet = [tuple(ray) for ray in library["alphabet"]]
    entries = [(frozenset(cut), frozenset(ones)) for cut, ones in library["cuts"]]
    for triple in sorted(anchor_representatives(alphabet)):
        anchors = set(triple)
        cuts = {cut for cut, ones in entries if anchors.isdisjoint(cut) and anchors - ones}
        free = set(range(49)) - anchors
        check_constraints(cuts, free, 24, f"anchor triple {triple}")
    print("All-weak anchor representatives at free-alphabet budget 24: 596 UNSAT")
    print("609/609 hitting systems independently returned UNSAT.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Usage: python pc322_recheck_sat.py DIRECTORY_CONTAINING_VERIFY_ALL")
    main(Path(sys.argv[1]).resolve())
