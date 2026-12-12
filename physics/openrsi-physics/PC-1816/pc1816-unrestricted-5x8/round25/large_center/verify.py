"""Exact replay and adaptive partition of the closed six-parameter central box."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("corrected_moment", HERE.parent / "angles/verify.py")
angle = module_from_spec(spec)
spec.loader.exec_module(angle)
RADIUS = 150  # in units of 1/2000
AXES = (5, 1, 3, 4, 0, 2)


def contain(outer, inner):
    return all(a <= x and y <= b for (a, b), (x, y) in zip(outer, inner))


def cover(region, boxes, depth=0):
    if any(contain(box, region) for box in boxes):
        return 1
    # The discovery partition is dyadic. Endpoints stay rational if an integer
    # interval has odd length: its two closed children meet at the floored midpoint.
    axis = AXES[depth % len(AXES)]
    lo, hi = region[axis]
    angle.forms.require(depth < 18 and lo < (lo + hi) // 2 < hi, f"uncovered region {region}")
    mid = (lo + hi) // 2
    count = 0
    for endpoints in ((lo, mid), (mid, hi)):
        half = list(region)
        half[axis] = endpoints
        intersect = [box for box in boxes if all(x < b and a < y
                     for (x, y), (a, b) in zip(half, box))]
        angle.forms.require(intersect, f"uncovered half {half}")
        count += cover(half, intersect, depth + 1)
    return count


def main():
    verified = {1: [], -1: []}
    for path in sorted((HERE / "certificates").glob("*.json.gz")):
        hand, bounds = angle.verify(path)
        verified[hand].append(bounds)
    region = [(c - RADIUS, c + RADIUS) for c in angle.moment.CENTER]
    for hand in (-1, 1):
        leaves = cover(region, verified[hand])
        print(f"PASS {len(verified[hand])} corrected moment certificates, {leaves} closed leaves, "
              f"half-width 3/40 in all six coordinates, chirality {hand:+}")


if __name__ == "__main__":
    main()
