"""Replay the four padded variations on the polynomial jet band."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

import finite_angle
import scale_angle
import scale_reduce
import scale_upper
from halfline_vertex import compile_cpp, sub

HASH = {
    "X": "f880604a9401b8fc3c4b5218f54210ff658b7555fc6111a4f696c72586386316",
    "L": "b6a9d65424c27e4233f27eaad10d4285e403476f2e555d09105333ee7e2f7252",
    "W": "fe659269307a2324bafbcacceae193d24cf2dece16b316a811b3c5894dcbe439",
    "U": "5841876821d524b922907d215172023b97865f87a50085e48b755c88572d277e",
    "B": "11888a9be04bde96f2bb41210507133e6b08b0048cff16ed81cec65d20d18176",
    "Z": "1066cde09a269f0555edc5464095fe290c3dfb539b698db24bef55a79db21c70",
}


def pad(s):
    s = sub(s, "out[i] = I(c[i], wide(rad));", "out[i] = I(c[i], wide(rad+0x1p-500));")
    s = sub(
        s,
        "out[i] = I(x.x, wide(x.r + rad));",
        "out[i] = I(x.x, wide(x.r + rad+0x1p-500));",
    )
    s = sub(
        s, "return a + I(0, wide(h));", "return a + I(0, wide(h+0x1p-500*(1+abs(b))));"
    )
    return s


def margins():
    # Absolute row sums on the unit tube in physical coordinates.
    R, G, a, L, p, J = 11, 2, 51, 806, 82, 806
    assert (
        max(
            2 * R + Q(3, 2),
            G + a,
            Q(3, 2) + R + a,
            p + 3 * a + 4 * L,
            R + 6 * p + 9 * a,
            3 * a + 2 * p + 5 * J,
        )
        < 10000
    )
    assert max(2, 2, 2, 8, 2 + 2 + 6 + 6, 10) < 100
    assert 81**2 > 2 * (40 * 81 + 4) and 3 * 50**2 > 2 * (40 * 81 + 4)
    assert 40 * 40 + 4 - 40**2 // 2 < 805
    # H >= h, log M <= H/2100, N >= 10^6 H.
    h = 21 * 10**12
    b = 10**6
    assert Q(10**18, h) + Q(10**7, 2100) < b
    assert Q(10**16, h) + Q(10**5, 2100) < 600
    assert Q(1, 6) - Q(37000, b) > Q(1, 8)
    assert Q(1, 3) - Q(15001, b) > Q(".30")
    assert min(Q(1, 8), Q(1, 3) - Q(36000, b)) - Q(2, b) > Q(".12")
    assert min(Q(".12"), Q(".30") - Q(35001, b)) - Q(15001, b) > Q(".10")
    assert Q(".10") - Q(40000, b) > Q(1, 40)
    assert h * b > 40 * 1000 and 2 + 480 * Q(3, 8) < 200
    d = Q(81, 1024)
    # log(10)<2.4, log(1024/81)<3.
    assert 220 * Q(24, 10) + 10 * 3 < 600
    assert 4 * 10**21 * d * d > b * (h + 2100 * 600)
    finite_angle.algebra()
    scale_reduce.margins()


def replay(opts, code, hashes, work, expected):
    assert set(code) == set(hashes)
    for k, s in code.items():
        assert sha256(s.encode()).hexdigest() == hashes[k], k
    assert len(set(work)) == len(work)
    if opts.source:
        print(code[opts.source], end="")
        return
    print("PASS partition, hashes and margins for", len(work), "roots", flush=True)
    if opts.algebra:
        return
    with TemporaryDirectory() as folder:
        exes = {}
        for k, s in code.items():
            path = Path(folder) / f"test{k}.cpp"
            path.write_text(s)
            exes[k] = path.with_suffix("")
            compile_cpp(path, exes[k])

        def run(key):
            k, *params = key
            counts, d = finite_angle.check(exes[k], tuple(params))
            assert min(counts.values()) >= 0 and d >= 0
            print(*key, *counts.values(), d, flush=True)
            return counts, d

        with ThreadPoolExecutor(opts.jobs) as pool:
            rows = list(pool.map(run, work))
    counts = sum((c for c, _ in rows), Counter())
    totals = (
        len(rows),
        *(counts[k] for k in ("cells", "positive", "excluded", "steps")),
        max(d for _, d in rows),
    )
    assert totals == expected, totals
    print("PASS total", *totals)


def options(doc, hashes):
    parser = ArgumentParser(description=doc)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--source", choices=hashes)
    parser.add_argument(
        "--algebra",
        action="store_true",
        help="Only check partitions, hashes and margins",
    )
    opts = parser.parse_args()
    if not __debug__ or opts.jobs < 1:
        parser.error("Use assertions and a positive job count")
    return opts


if __name__ == "__main__":
    opt = options(__doc__, HASH)
    work = sorted(scale_upper.keys(True), key=lambda k: (k[3], -k[1], k[2]))
    scale_upper.check_coverage(work, True)
    code = {"U": scale_upper.source(), "L": finite_angle.source()}
    code.update((k, scale_angle.source(k)) for k in scale_angle.HASH)
    if not opt.source:
        margins()
    replay(
        opt,
        {k: pad(s) for k, s in code.items()},
        HASH,
        work,
        (1700, 5520894, 856238, 1905059, 279710389, 26),
    )
