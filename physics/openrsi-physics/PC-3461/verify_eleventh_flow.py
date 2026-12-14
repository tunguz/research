"""Exact checks of the ELEVENTH_FLOW.md covers and saved records."""

from contextlib import redirect_stdout
from fractions import Fraction as Q
from hashlib import sha256
from io import StringIO
from itertools import product
from pathlib import Path
from subprocess import run
from sys import executable

import eleventh_flow as flow
from verify_compact_flow import exp_bounds
from verify_ninth_flow import k, z
from verify_eighth_flow import tangent


def A(m):
    return 2 * m**3 * (1 - m)


def bounds():
    left, h, b, r, u = map(lambda n: Q(n, 1024), (462, 472, 475, 480, 484))
    end = Q(476, 1024)
    assert end == Q(119, 256) and k(end) == Q(284658743439, 17592186044416)
    assert k(h) > k(end) > Q(1, 2**44)
    assert exp_bounds(10 * z(462))[0] > Q(100, 3)
    assert exp_bounds(10 * z(484))[0] > 64
    assert exp_bounds(11 * z(480))[1] < 128
    assert exp_bounds(11 * z(476))[0] > 76
    assert exp_bounds(11 * z(492))[0] > 128
    assert Q(472, 1024) == Q(59, 128) and r == Q(15, 32)
    # P ≥ 2/9. The low X pieces are inside the P ≥ 1 cut.
    low = Q(11, 16)
    assert Q(1, 2) / Q(2, 9) == Q(3, 2) ** 2
    assert 2 * left * (1 - left) > low**2
    for m0, m1, t0, t1, k0, k1, B0, B1, xmax, i, j in [
        (
            left,
            u,
            Q(1, 64),
            Q(3, 100),
            ".01284",
            ".02162",
            ".00157",
            ".00335",
            Q(3, 2),
            9,
            5,
        ),
        (h, r, Q(1, 128), Q(1, 64), ".01453", ".01780", ".00080", ".00171", low, 3, 3),
    ]:
        # Every floating-point decimal cut has much more than a rounding unit of slack.
        assert Q(k0) + Q(1, 10**9) < k(m1) < k(m0) < Q(k1) - Q(1, 10**9)
        assert Q(B0) + Q(1, 10**9) < A(m0) * t0 < A(m1) * t1 < Q(B1) - Q(1, 10**9)
        assert m0**2 * Q(16, 99) * t0 > Q(1, 64) ** 2
        assert (m1 * xmax) ** 2 * t1 < Q(i, 64) ** 2
        assert ((1 - 2 * m0) * xmax / 2) ** 2 < t0 * Q(j, 8) ** 2
        # The angular bisection endpoints are dyadics.
        assert m0.denominator <= 1024 and m1.denominator <= 1024
    assert left == Q(".451171875") and u == Q(".47265625") and b == Q(".4638671875")
    assert h == Q(".4609375") and r == Q(".46875")
    print("PASS ratio bounds, angular margins and both axis meshes")
    top = k(Q(1, 3))
    print(
        "Strip endpoint",
        k(end),
        float(k(end)),
        "percent",
        float(100 * (1 - k(end) / top)),
    )


def grids():
    keys = list(flow.tiles())
    assert len(keys) == len(set(keys))

    def part(i):
        return {key[1:] for key in keys if key[0] == i}

    assert part(0) == set(product([1], range(103, 108), range(462, 472)))
    assert part(1) == set(product([1], range(103, 108), range(472, 475)))
    assert part(2) == set(product(range(1, 22), range(1, 9), range(5)))
    assert part(3) == set(product([1], range(16)))
    assert part(7) == set(product([1], range(16)))
    assert part(4) == set(product([1], range(101, 105), range(472, 476)))
    assert part(6) == set(product([1], range(101, 105), range(476, 480)))
    assert part(5) == set(product(range(8, 22), range(1, 3), range(3)))
    slopes = []
    for n in range(462, 480):
        m = Q(2 * n + 1, 2048)
        x = 64 * (1 - 2 * m) * (3 - 4 * m) / (2 * m**4)
        slope = round(x)
        assert abs(x - slope) < Q(49999, 100000) and 0 < slope < 96
        slopes.append(slope)
    w = Q(3, 2) / 2048
    assert 0 < Q(3, 256) - w and Q(3, 256) + w < Q(1, 64)
    assert Q(3, 100) < Q(8, 256) - w and Q(8, 256) + w < 1
    assert 0 < Q(1, 256) - w and Q(1, 256) + w < Q(1, 128)
    assert Q(1, 64) < Q(5, 256) - w and Q(5, 256) + w < 1
    print("PASS closed covers", len(keys), "tiles, tilt numerators", slopes)


def logs():
    path = Path(__file__).with_name("eleventh_flow_tiles.txt")
    rows = path.read_text().splitlines()
    flow.audit(rows)
    assert [tuple(map(int, row.split()[:-7])) for row in rows] == list(flow.tiles())
    for bad in (
        rows[:-1],
        rows + [rows[1]],
        [rows[0] + " 0", *rows[1:]],
        [" ".join(rows[0].split()[:-1] + ["99"]), *rows[1:]],
    ):
        try:
            with redirect_stdout(StringIO()):
                flow.audit(bad)
        except ValueError:
            continue
        raise AssertionError("Malformed grid was accepted")
    print("PASS missing, duplicate, malformed, excessive-depth records rejected")
    print(path.name, sha256(path.read_bytes()).hexdigest())
    for i, label in enumerate(flow.LABELS):
        print(label, sha256(flow.source(i).encode()).hexdigest())


def dependencies():
    """Check every new saved flow grid with its own audit, without integration."""
    root = Path(__file__).resolve().parent
    tiles = steps = 0
    for name in (
        "ninth_flow",
        "ten_band",
        "ten_x",
        "axis_slice",
        "axis_tail",
        "eleven_small_x",
        "eleventh_flow",
    ):
        path = root / (name + "_tiles.txt")
        if name != "eleventh_flow":
            cmd = [executable, "-B", name + ".py", "--audit", path.name]
            run(cmd, cwd=root, check=True, stdout=-1)
        rows = path.read_text().splitlines()
        count = sum(int(row.split()[-5]) for row in rows)
        print("PASS", name, len(rows), count, sha256(path.read_bytes()).hexdigest())
        tiles += len(rows)
        steps += count
    assert (tiles, steps) == (8750, 1703832616)
    print("Total new flow tiles", tiles, "trial steps", steps)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    tangent()
    bounds()
    grids()
    logs()
    dependencies()
