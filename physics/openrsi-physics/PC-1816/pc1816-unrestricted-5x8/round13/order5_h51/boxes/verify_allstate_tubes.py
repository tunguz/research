#!/usr/bin/env python3
"""Check the all-state eight-word Farkas bundles, with exact perturbation bounds."""
from fractions import Fraction as F
import gzip
from itertools import combinations
import json
from math import isqrt

from verify_tubes import HERE, WORDS, geometry, kernel, slot_supports, WIDTHS


def real(z):
    return z, (F(0), F(0))


def algebraic_unitary(label):
    def q(n, d=1):
        v = F(n, d)
        return v, v

    def neg(iv):
        return -iv[1], -iv[0]

    def radical(n):
        den = 10**12
        lo = isqrt(n * den * den)
        return F(lo, den), F(lo + 1, den)

    if label == "F3":
        return [
            [
                kernel.civ_mul(real(kernel.ALG["inv_s3"]), kernel.ALG["w3"][(i * j) % 3])
                for j in range(3)
            ]
            for i in range(3)
        ]
    if label == "H0":
        return [[real(q(v, 3)) for v in row] for row in ((1, 2, 2), (2, 1, -2), (2, -2, 1))]
    name, sep, perm = label.rpartition("_p")
    if not sep or perm not in ("0", "1", "2"):
        raise ValueError("unrecognized algebraic unitary")
    if name == "U_ico":
        sl, sh = radical(5)
        one = q(1, 2)
        phi = ((1 + sl) / 4, (1 + sh) / 4)
        minus_inv = ((1 - sh) / 4, (1 - sl) / 4)
        mat = ((one, minus_inv, phi), (phi, one, minus_inv), (minus_inv, phi, one))
    elif name == "U_peres":
        sl, sh = radical(2)
        r = (sl / 2, sh / 2)
        mat = ((r, q(1, 2), q(1, 2)), (r, q(-1, 2), q(-1, 2)), (q(0), r, neg(r)))
    else:
        raise ValueError("unrecognized algebraic unitary")
    return [[real(v) for v in mat[(i + int(perm)) % 3]] for i in range(3)]


def case_geometry(unitary, radius):
    if unitary["kind"] == "ckm":
        return geometry(list(map(F, unitary["half_angle_fractions"])), radius, unitary["sc"])
    if unitary["kind"] == "fourier_moduli":
        # Half angles t1=t3=sqrt(2)-1, t2=sqrt(3)-sqrt(2).
        den = 10**12
        l2, l3 = [F(isqrt(n * den * den), den) for n in (2, 3)]
        h2, h3 = l2 + F(1, den), l3 + F(1, den)
        degrees = unitary["degrees"]
        acute = min(degrees, 180 - degrees)
        if acute == 90:
            t4 = (F(1), F(1))
        elif acute == 30:
            t4 = (2 - h3, 2 - l3)
        elif acute == 80:
            # tan(3*40°)=-sqrt(3). The bracket for the squared triple-angle
            # polynomial isolates the unique root with arctan(t) in (30°,45°),
            # where tan(3*arctan(t)) is negative and strictly increasing.
            t4 = (F(8390996311, 10**10), F(8390996312, 10**10))

            def pol(x):
                return x**6 - 33 * x**4 + 27 * x * x - 3

            if not pol(t4[0]) > 0 > pol(t4[1]):
                raise ArithmeticError("invalid tan(40°) enclosure")
        else:
            raise ValueError("unexpected Fourier angle")
        angles = ((l2 - 1, h2 - 1), (l3 - h2, h3 - l2), (l2 - 1, h2 - 1), t4)
        box = [
            (max(F(0), lo - radius), min(top, hi + radius)) for (lo, hi), top in zip(angles, WIDTHS)
        ]
        U = kernel.u_box_intervals("H_5_1", *box, 1 if degrees <= 90 else -1)
        return kernel.bases_intervals_and_centers("H_5_1", U, 10**8)
    if unitary["kind"] != "algebraic":
        raise ValueError("unknown unitary specification")
    U = algebraic_unitary(unitary["label"])
    ctrs, etas = kernel.bases_intervals_and_centers("H_5_1", U, 10**8)
    for row in etas[1:]:
        for j in range(3):
            row[j] += radius
    return ctrs, etas


def pair_bundle(pair, bundle, centres, errors):
    # Hermitian forms have integral diagonal, Re and Im upper-triangle components.
    planes, lines = slot_supports(*pair)
    if len(bundle["forms"]) != len(bundle["cut_words"]) + 1:
        raise ValueError("cut count mismatch")
    forms = bundle["forms"]
    if any(len(h) != 9 or any(type(v) is not int for v in h) for h in forms):
        raise ValueError("invalid Hermitian form")
    P = kernel.unpack_herm_zi(forms[0])
    if not all(kernel.verify_plane_perturbed_zi(P, centres[i][j], errors[i][j]) for i, j in planes):
        raise ValueError("pair plane not strictly positive")
    if not all(
        kernel.verify_line_perturbed_zi(P, centres[i][j], errors[i][j], centres[k][l], errors[k][l])
        for (i, j), (k, l) in lines
    ):
        raise ValueError("pair line not strictly positive")
    for w, h in zip(bundle["cut_words"], forms[1:]):
        if len(w) != 6 or any(type(x) is not int or x not in (0, 1, 2) for x in w):
            raise ValueError("invalid single word")
        H = kernel.unpack_herm_zi(h)
        if not all(
            kernel.verify_plane_perturbed_zi(H, centres[i][j], errors[i][j])
            for i, j in enumerate(w)
        ):
            raise ValueError("word cut not strictly positive")
    total = kernel.unpack_herm_zi([-sum(col) for col in zip(*forms)])
    if not kernel.zi_is_pd_3x3(total):
        raise ValueError("sum of forms fails strict separation")


def main():
    docs = json.loads(gzip.decompress((HERE / "allstate_tubes.json.gz").read_bytes()))
    pts = json.loads((HERE.parent / "points/inputs.json").read_text())
    lookup = {p["label"]: p for p in pts}
    labels = set()
    cases = {}
    pairs = 0
    for doc in docs:
        name = doc["label"]
        if name in labels:
            raise ValueError("duplicate centre")
        labels.add(name)
        p = lookup[name]
        radius = F(doc["parameter_radius"])
        if radius <= 0:
            raise ValueError("nonpositive radius")
        centres, errors = case_geometry(p["unitary"], radius)
        words = doc["eight_words"]
        if (
            len(words) != 8
            or len(set(words)) != 8
            or any(type(w) is not int or not 0 <= w < len(WORDS) for w in words)
        ):
            raise ValueError("invalid word witness")
        if len(doc["bundles"]) != 28:
            raise ValueError("missing pair bundle")
        for edge, b in zip(combinations(words, 2), doc["bundles"]):
            if sorted(edge) != b["pair"]:
                raise ValueError("wrong pair")
            pair_bundle(edge, b, centres, errors)
            pairs += 1
        cases[p["category"]] = cases.get(p["category"], 0) + 1
    print(
        json.dumps(
            {
                "all_state_neighbourhoods": len(labels),
                "pair_bundles": pairs,
                "by_category": cases,
                "minimum_radius": str(min(F(d["parameter_radius"]) for d in docs)),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
