#!/usr/bin/env python3
"""Check every word pair throughout rational parameter and marginal neighbourhoods."""
from fractions import Fraction
from hashlib import sha256
from importlib.util import spec_from_file_location, module_from_spec
from itertools import combinations, product
import gzip
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
KERNEL = HERE.parents[2] / "round11/order5_m6/verify_order5_m6_r11.py"
if (
    sha256(KERNEL.read_bytes()).hexdigest()
    != "00ec5a1d3ab85b251fbb60452cff1ac99f519df860f57e83c39894c9964600d1"
):
    raise ValueError("unrecognized round-eleven interval kernel")
spec = spec_from_file_location("order5_r11", KERNEL)
kernel = module_from_spec(spec)
spec.loader.exec_module(kernel)
WORDS = tuple(product(range(3), repeat=6))
WIDTHS = (Fraction(5, 12), Fraction(1, 3), Fraction(5, 12), Fraction(1))


def slot_supports(a, b):
    a, b = set(enumerate(WORDS[a])), set(enumerate(WORDS[b]))
    shared = a & b
    return sorted(shared), list(product(sorted(a - shared), sorted(b - shared)))


def word_pair_valid(a, b, packed, diagonal, state_radius, centres, errors):
    H = kernel.unpack_herm_zi(packed)
    weight = sum(diagonal)
    gap = -sum(x * y for x, y in zip(packed[:3], diagonal))
    norm_squared = sum(x * x for x in packed[:3]) + 2 * sum(x * x for x in packed[3:])
    if gap <= 0 or gap * gap <= (state_radius * weight) ** 2 * norm_squared:
        return False
    planes, lines = slot_supports(a, b)
    for x, j in planes:
        if not kernel.verify_plane_perturbed_zi(H, centres[x][j], errors[x][j]):
            return False
    for (x, j), (y, k) in lines:
        if not kernel.verify_line_perturbed_zi(
            H, centres[x][j], errors[x][j], centres[y][k], errors[y][k]
        ):
            return False
    return True


def make_box(centre, rho):
    return [(max(Fraction(0), x - rho), min(top, x + rho)) for x, top in zip(centre, WIDTHS)]


def geometry(centre, radius, sign):
    box = make_box(centre, radius)
    U = kernel.u_box_intervals("H_5_1", *box, sign)
    return kernel.bases_intervals_and_centers("H_5_1", U, 10**8)


def verify(entries):
    labels = set()
    checked = 0
    for row in entries:
        label = row["label"]
        if label in labels:
            raise ValueError("duplicate tube")
        labels.add(label)
        # Reconstruct the chart coordinates from the original scan labels.
        tag, *parts = label.split("_")
        if tag not in ("r3g", "g"):
            raise ValueError("unexpected grid label")
        sign = int(parts.pop())
        centre = [Fraction(x) for x in parts]
        if tag == "r3g":
            centre.append(Fraction(0))
        if (
            len(centre) != 4
            or sign not in (-1, 1)
            or not all(0 <= x <= hi for x, hi in zip(centre, WIDTHS))
        ):
            raise ValueError("invalid centre")
        diag = row["diagonal"]
        if len(diag) != 3 or any(type(x) is not int or x <= 0 for x in diag):
            raise ValueError("invalid marginal")
        r, d = Fraction(row["parameter_radius"]), Fraction(row["state_radius"])
        if min(r, d) <= 0:
            raise ValueError("nonpositive radius")
        centres, errors = geometry(centre, r, sign)
        words = row["eight_words"]
        if (
            len(set(words)) != 8
            or len(words) != 8
            or not all(type(w) is int and 0 <= w < 729 for w in words)
        ):
            raise ValueError("invalid eight-word witness")
        seps = row["separators"]
        if len(seps) != 28:
            raise ValueError("missing pair")
        for (a, b), h in zip(combinations(words, 2), seps):
            if len(h) != 9 or any(type(x) is not int for x in h):
                raise ValueError("integer Hermitian coordinates required")
            if not word_pair_valid(a, b, h, diag, d, centres, errors):
                raise ValueError(f"failed tube {label}, pair {a},{b}")
            checked += 1
    return checked


def main():
    entries = json.loads(gzip.decompress((HERE / "grid_tubes.json.gz").read_bytes()))
    pairs = verify(entries)
    counts = {
        name: sum(r["label"].startswith(p) for r in entries)
        for name, p in (("real", "r3g_"), ("complex", "g_"))
    }
    print(
        json.dumps(
            {
                "tubes": len(entries),
                "grid_centres": counts,
                "pair_certificates": pairs,
                "minimum_parameter_half_width": str(
                    min(Fraction(r["parameter_radius"]) for r in entries)
                ),
                "minimum_marginal_Frobenius_radius": str(
                    min(Fraction(r["state_radius"]) for r in entries)
                ),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
