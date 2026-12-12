"""Replay the incidence screen and exact bounds in the forced-plane proof."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path

CENSUS = Path(__file__).resolve().parents[2] / "round12/shared_ray_exclusions/aa_sharing_census_r11.json"
DIGEST = "8051cc348df6e89f252e7b01b65d109d3b0f0bb374d541547c4a26955bbff095"
PREVIOUS = {
    "5x8": {9, 10, 12, 14, 15, 16, 17, 18},
    "6x7": {23, 25, 26, 33, 38, 39, 40, 42, 43, 44, 45, 46},
}
EXPECTED = {
    "5x8": [(11, 0, 694887)],
    "6x7": [(30, 0, 631614), (32, 2, 1398846), (41, 1, 905308)],
}


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def directly_forced(bases):
    for s in set.union(*bases):
        neighbours = set.union(*(basis for basis in bases if s in basis)) - {s}
        if all(basis & neighbours for basis in bases):
            return True
    return False


def anchors(bases):
    for s in sorted(set.union(*bases)):
        axes = [tuple(sorted(basis - {s})) for basis in bases if s in basis]
        children = [basis for basis in bases if s not in basis]
        if len(axes) > 3:
            continue
        neighbours = {ray for pair in axes for ray in pair}
        if any(not (basis & neighbours) for basis in children):
            continue
        # For either sign of w, parents offer exactly one ray in each pair.
        for choices in product((0, 1), repeat=len(axes)):
            positive = {p[i] for i, p in zip(choices, axes)}
            negative = neighbours - positive
            if all(sum(basis.isdisjoint(side) for basis in children) > 1
                   for side in (positive, negative)):
                break
        else:
            yield s


def check_census():
    raw = CENSUS.read_bytes()
    check(sha256(raw).hexdigest() == DIGEST, "census digest")
    total = 0
    for shape, data in json.loads(raw)["shapes"].items():
        residual = set()
        new = []
        forced = set()
        for row in data["hypergraphs"]:
            if not row["k_AA"] or row["ha_idx"] in PREVIOUS[shape]:
                continue
            label = row["ha_idx"]
            check(label not in residual, "repeated label")
            residual.add(label)
            bases = [set(triple) for triple in row["tris"]]
            check(len(bases) == data["m"] and all(len(b) == 3 for b in bases)
                  and all(len(a & b) <= 1 for a, b in combinations(bases, 2)), "invalid incidence")
            if directly_forced(bases):
                forced.add(label)
            matches = list(anchors(bases))
            if matches:
                new.append((label, matches[0], row["total"]))
        check(len(residual) == {"5x8": 11, "6x7": 37}[shape], "prior count")
        check(new == EXPECTED[shape], "plane applications")
        two_children = {27, 31} if shape == "6x7" else set()
        resolved = {label for label, _, _ in new} | two_children
        check(forced == resolved, "remaining incidence-forced planes")
        remaining = sorted(residual - resolved)
        check(len(remaining) == (10 if shape == "5x8" else 32), "round-wide residual")
        total += sum(count for _, _, count in new)
        print(f"{shape}: new (type, anchor, skeletons) {new}. Round-wide residual {remaining}.")
    check(total == 3630655, "skeleton sum")


def check_witness_bounds():
    # Five samples of A establish the polynomial identities of degree <= 4.
    t = Q(1, 2)
    for A in (Q(0), Q(1, 12), Q(1, 6), Q(1, 3), Q(1, 2)):
        d, B, C = A+t, -A-1, A+2
        ell2 = 1-d*d
        for z in (Q(0), Q(1, 3), Q(1)):
            check(A-C*z*z+2*z == (1-z)*(A+C*z), "child outcome")
        diag = (B*C, A*C+1, 1-t*t)
        trace = sum(diag)
        norm2 = sum(k*k for k in diag) + 2*(C*C*ell2+B*B+ell2)
        check(trace == -A-Q(1, 4), "adjugate trace")
        check(24*(norm2-trace*trace/3) == (10*A+19)**2, "traceless adjugate norm")
    check(4*19 > 10 and 47**2*24 > 228**2, "strict trace margin on closed ball")
    print("Adjugate trace and norm identities passed. Closed Frobenius radius 1/47.")


if __name__ == "__main__":
    check_witness_bounds()
    check_census()
