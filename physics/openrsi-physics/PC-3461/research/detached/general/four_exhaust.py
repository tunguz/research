"""Replay the all-orders localization from four_exhaust.md."""

import argparse
import gzip
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys
import tempfile

import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions.")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "order_three"))
import flux


def checks():
    # Seed, Taylor enclosure, Sturm spacing, flux and terminal barriers.
    flux.constants()
    assert Q(32, 729) < Q(45, 1024) < Q(0.044)
    assert Q(2.83) ** 2 > 8
    assert Q(0.41) / (1 - Q(0.4) ** 2) < Q(0.51)
    assert 96 * 128 * 56 == 688128
    assert 32 * 128 * 56 == 229376
    assert Q(32, 128) == Q(1, 4)
    assert Q(32, 3*128) == Q(1, 12)
    assert Q(32, 3)*Q(3, 4096) == Q(1, 128)
    # 196 + (21/2) log(169*128/3) < 290
    assert sum(Q(188, 21)**k/sp.factorial(k) for k in range(20)) > Q(169*128, 3)
    assert Q(3, 64) / Q(15, 16) == Q(1, 20)
    assert Q(45375, 2**20)*(1-Q(1, 2**14)) == Q(743378625, 2**34)
    assert Q(0.5625) == Q(9, 16)
    assert Q(0.28125) == Q(9, 32)
    assert Q(0.625) == Q(5, 8)
    assert Q(2.125) == Q(17, 8)
    assert Q(1, 64) / Q(17, 8) == Q(1, 136)
    q = sp.symbols("q")
    t = q / (2 * (1 - q))
    assert t.subs(q, Q(1, 8)) == Q(1, 14)
    assert t.subs(q, Q(61, 64)) == Q(61, 6)
    assert Q(2*3, 32)*Q(11, 128) == Q(33, 2048)
    assert Q(2*3, 8)*Q(15, 16) == Q(45, 64)
    assert t.subs(q, Q(1, 128)) == Q(1, 254)
    assert t.subs(q, Q(255, 256)) == Q(255, 2)
    assert Q(2, 32 * 136) == Q(1, 2176)
    # At g=0 the incoming cap has P = D*x/2 + O(x^2).
    x, p, D = sp.symbols("x p D")
    G = p * x + (D - 2 * p) * x**2 / 2
    Qcap = x - x**2
    H = G * (2 * G * (1 - G) + sp.diff(Qcap * sp.diff(G, x), x))
    H -= Qcap * sp.diff(G, x) ** 2
    assert sp.expand(H).coeff(x, 1) == 0
    assert sp.expand(H).coeff(x, 2) == p * D / 2
    print("PASS initial and limiting jet bounds", flush=True)


def audit(path, mode):
    """Check every retained inequality independently with integer arithmetic."""
    unit = 1 << 49
    grid = 1 << 31
    volume, leaves = 0, 0
    squares = set()
    touching = 0
    with path.open() as f:
        assert next(f).strip() == "square alpha11 beta11 g38 rg38 q38 rq38 z38 rz38"
        for line in f:
            m, a, b, g, h, q, r, z, d = map(int, line.split())
            i, j = divmod(m, 128)
            assert 0 <= m < 96 * 128 and h > 0 and r > 0 and d > 0
            assert max(abs(a), abs(b)) <= 128 * 2048
            assert i * grid <= g - h and g + h <= (i + 1) * grid
            assert j * grid <= q - r and q + r <= (j + 1) * grid
            assert -(1 << 38) <= z - d and z + d <= 49 * (1 << 38)
            # Scale g,q,w by 2^49. The shear then has integer coefficients
            # acting on the input coordinates scaled by 2^38.
            w = z * 2048 + a * (g - i * grid - grid // 2) + b * (q - j * grid - grid // 2)
            t = d * 2048 + abs(a) * h + abs(b) * r
            wl, wh = w - t, w + t
            gl, gh = (g - h) * 2048, (g + h) * 2048
            ql, qh = (q - r) * 2048, (q + r) * 2048
            assert gh * 16 < 9 * unit and ql * 128 > unit and qh * 256 < 255 * unit
            assert wl * 32 > 9 * unit and (gl + wl) * 8 > 5 * unit and (gh + wh) * 8 < 17 * unit
            pl, ph = (unit - qh) * wl, (unit - ql) * wh
            dl, dh = ql * wl, qh * wh
            assert 64 * pl * dl > unit**4 and 4 * ph * dh < unit**4
            if mode == "lower":
                assert gh*4 <= unit and ql*8 > unit and qh*64 < 61*unit
                assert wl*16 > 11*unit and wh*16 < 15*unit
                assert 64*pl*dl > 3*unit**4 and 16*ph*dh < 3*unit**4
            if mode == "four":
                assert min(pl, dl)*80 > unit**2
                assert gl == 0 or 128*gl >= unit
            volume += 8 * h * r * d
            touching += int(gl == 0)
            leaves += 1
            squares.add(m)
    # Compare the volume at scale 2^114 to the original prism of volume 36.
    assert volume > 0 and leaves > 0
    assert volume * 10000 < 61 * 36 * 2**114
    print(f"PASS exact integer checks on {leaves} leaves in {len(squares)} squares")
    print(f"Leaves touching g=0: {touching}")
    print(f"Retained volume fraction of the full prism {Q(volume, 36 * 2**114)}")


def replay(jobs, boxes, mode):
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "four_exhaust"
        subprocess.run(
            ["clang++", *flux.middle.FLAGS, HERE / "four_exhaust.cpp", "-o", exe],
            check=True,
        )
        mesh = Path(tmp) / "boxes.txt"
        subprocess.run([exe, str(jobs), mode, mesh], check=True)
        audit(mesh, mode)
        if mode == "four":
            expected = gzip.decompress((HERE / "four_candidates.txt.gz").read_bytes())
            if mesh.read_bytes() == expected:
                print("PASS regenerated the recorded order-four cover byte for byte")
            else:
                raise RuntimeError("Cover differs from the recorded mesh. Check compiler and tilts.")
        if boxes:
            with boxes.open("xb") as target:
                target.write(mesh.read_bytes())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8, choices=range(1, 33))
    parser.add_argument("--boxes", type=Path, help="save all retained tilted boxes")
    select = parser.add_mutually_exclusive_group()
    select.add_argument("--order-four", action="store_const", dest="mode", const="four",
                        help="apply the additional order-four maximum tests")
    select.add_argument("--lower", action="store_const", dest="mode", const="lower",
                        help="refine the K <= 1/128 bounds after the base proof")
    parser.set_defaults(mode="base")
    args = parser.parse_args()
    if args.boxes and args.boxes.exists():
        parser.error("Use a new path for the box export.")
    checks()
    replay(args.jobs, args.boxes, args.mode)
