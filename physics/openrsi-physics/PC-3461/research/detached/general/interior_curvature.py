"""Interval replays for the variable-K estimate in interior_curvature.md."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from halfline_vertex import compile_cpp, section, sub

ROOT = Path(__file__).resolve().parents[3]


def margins():
    a0 = Q(81, 1024) ** 2
    e = Q("2e-6")
    h = Q("4.5e-6")
    assert e * a0**2 > Q("7.83e-11")
    assert Q(4, 81) * Q(".9999") / 10000 - e / 8 > h
    assert Q(4, 9) * h * (1 - 3 * h) > Q(9, 16) * e
    assert Q(4, 9 * 81 * 6) > 30 * e
    assert a0 / 3 > Q(1, 512) and Q(11, 4) * 512**2 < 2**21
    assert e * 9 < Q(".000019")
    rho = 7 * Q(1, 128) + 5 * Q(".000019")
    assert rho < Q(".056")
    assert a0**2 > (1 + rho) / 256**2 and e * (1 + rho) < Q("2.15e-6")
    assert Q(".00625") < 3 * Q(43964, 131072) - 1 < a0
    # First step of the second propagation.
    w = Q(1, 65536)
    a = Q(".00625")
    assert e / a <= Q(".00032")
    assert 3 * Q(".000104") + Q(".0000421") < Q(".0004")
    assert Q("1.001") * w * Q(".335") / (10 * a) < Q(".01") ** 2
    assert 1 + w * Q(".335") * Q("4.8") / a < Q("1.2")
    assert w * Q(".335") * (664 + Q("1.03") * Q("4.8")) / a < 1


def load(name, digest):
    s = (ROOT / name).read_bytes()
    if sha256(s).hexdigest() != digest:
        raise ValueError(f"Review changes to {name}")
    return s.decode()


def slopes():
    s = load(
        "quadratic_mode.cpp",
        "42a728970344e28bb37c595a109afd5edd06d7f89dae157efded7edc9bc1d28b",
    )
    s = sub(s, "-8, .00019", "-9, .000019")
    s = sub(s, "-6, .00000215", "-8, .00000215")
    return sub(
        s,
        "depth > 3 && Flow(a).verify(8)",
        "depth > 1 && Flow(a).verify(8)) || (depth > 5 && Flow(a).verify(11)",
    )


def transfer():
    s = load(
        "quadratic_cut.cpp",
        "95aba1c6753cd9b0f7f972ae4e5bd6a539274d7c90a6397da9bdf9c0fbdefbd6",
    )
    # Freeze m and the oscillator divisor. Vary v by a^2 at fixed g,lambda.
    s = section(s, "        b(sym", "        mu(u,", "        b(sym(b0), 0),\n")
    s = section(s, "  // Unconditional", "  D g = 1 - 2 * m", "")
    s = section(
        s,
        ", u = 2 - 4 * g",
        "  auto [G, V, Q, R0, dG] = f.at",
        """;
  I dK = 2*g.v*sq(a.v)*(B1.v+2*(1-g.v)*P.v);
""",
    )
    s = sub(
        s,
        "3 * Z.v * Z.d);",
        """3 * Z.v * Z.d +
                sq(h.v)*dK/(2*sq(a.v)*G.v*G.v*G.v*sq(L.v)));""",
    )
    return sub(s, "j = 44628", "j = 43964")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    codes = {"slopes": slopes(), "transfer": transfer()}
    parser.add_argument("--source", choices=codes)
    args = parser.parse_args()
    if not __debug__:
        parser.error("Enable assertions")
    margins()
    if args.source:
        print(codes[args.source], end="")
    else:
        with TemporaryDirectory() as tmp:
            for name, code in codes.items():
                exe = Path(tmp) / name
                path = exe.with_suffix(".cpp")
                path.write_text(code)
                compile_cpp(path, exe)
                run([exe], check=True)
