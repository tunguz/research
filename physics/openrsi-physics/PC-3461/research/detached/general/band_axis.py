"""Check the small-warp part of the restricted band. See band_axis.md."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

import band_width as band
import core_graph as core
from contact_middle import check as axis_check
from halfline_vertex import compile_cpp, section, sub


def axis():
    s = core.axis(True)
    s = section(
        s,
        "  assert(power>=",
        "  bool ok=cover(st,g,H);",
        """  assert(power>=5 && power<=7 && n>=30 && n<=47);
  double t=ldexp(.5,-power);
  ver=2;lo=1./8;upM=.875;ref=0.;beta=-.5;tilt=1.5;shear=1.;
  I st(.75,.0625),g(3*t,t),H((n+.5)/128.,1./256);
  if(n>=31 && n<=33)st=I(.75,.0078125);
""",
    )
    s = sub(s, "Y.hi()<.1875", "Y.hi()<.25")
    return s


def near():
    s = axis()
    s = sub(
        s,
        "    u.slope = u.slope / 512.;",
        """    assert(ver==2);
    u.slope = (u.slope-2.875*lam-5.5*(rad-.25)) / 512.;""",
    )
    s = sub(
        s,
        "    T Y = R.plus(H,G,-beta);",
        """    T X=R.plus(H,R.point(-.25));
    T V=R.plus(R.scale(G,1.71875),X,2.875);
    M=R.plus(R.plus(M,R.mul(G,V)),R.mul(X,X),2.75);
    T Y = R.plus(H,G,-beta);""",
    )
    s = sub(
        s,
        "    I Y = H - beta * g;",
        """    I y=H-.25;
    M=M+g*(1.71875*g+2.875*y)+2.75*sq(y);
    I Y = H - beta * g;""",
    )
    s = section(
        s,
        "  double a0 =",
        "  double x = a.x;",
        """  double v=.65*P.r,h=max(v,H.r);
  I &a=s.r>min(h,max(.04*h,.13*abs(s.x-.75)))?s:v>H.r?P:H;
""",
    )
    s = sub(s, "  if(n>=31 && n<=33)st=I(.75,.0078125);", "  st=I(.75,.0078125);")
    return s


def high():
    s = band.surface()
    s = section(
        s,
        "  bool ok;",
        '  printf("%d %d %d',
        """  assert(mode>=5&&mode<=7&&i==0&&j>=6&&j<=9);
  double t=ldexp(.5,-mode);
  g=I(3*t,t);
  bool ok=cover(g,P,I(0.,q/16));
""",
    )
    return sub(
        s, "min(3*h,max(.075*h,.25*abs(s.x)))", "min(2*h,max(.16*h,.25*abs(s.x)))"
    )


GRID = band.GRID


def proof(n, p, near):
    t = Q(1, 2 ** (p + 1))
    start, stop = 2 * t, 4 * t
    cap = Q(1, 128) if near or n in (31, 32, 33) else Q(1, 16)
    worst = 0
    for j in (4, 5):
        a, b, c, h, k, l = GRID[j]
        g0 = Q(1, 64)
        p0 = Q(2 * j + 1, 32)

        def visit(g, G, m, M, depth):
            nonlocal worst
            if m + g / 2 > p0 + Q(1, 32) or M + G / 2 < p0 - Q(1, 32):
                return 0
            r, v = (G - g) / 2, (M - m) / 2
            u = (g + G) / 2
            y = (m + M) / 2
            P = y + u / 2
            x, z = u - g0, P - p0
            d1, d2 = b + 2 * h * x + k * z, c + k * x + 2 * l * z
            f = u + P + a + x * (b + h * x + k * z) + z * (c + l * z)
            dg, dy = Q(3, 2) + d1 + d2 / 2, 1 + d2
            A, B, C = h + k / 2 + l / 4, k + l, l
            if near:
                Y = y - Q(1, 4)
                alpha, beta, gamma = Q(55, 32), Q(23, 8), Q(11, 4)
                f -= alpha * u * u + beta * u * Y + gamma * Y * Y
                dg -= 2 * alpha * u + beta * Y
                dy -= beta * u + 2 * gamma * Y
                A -= alpha
                B -= beta
                C -= gamma
            error = (
                abs(f - Q(3, 4))
                + abs(dg) * r
                + abs(dy) * v
                + abs(A) * r * r
                + abs(B) * r * v
                + abs(C) * v * v
                + Q(1, 512)
            )
            if error <= cap:
                worst = max(error, worst)
                return 1
            assert depth < 16, (p, n, j, error, cap)
            if r >= v:
                return 1 + visit(g, u, m, M, depth + 1) + visit(u, G, m, M, depth + 1)
            return 1 + visit(g, G, m, y, depth + 1) + visit(g, G, y, M, depth + 1)

        visit(start, stop, Q(n, 128), Q(n + 1, 128), 0)
    return worst


def coeffs(poly, g, p, r, t):
    # Substitute x=g+r*u and y=p+t*v in local coordinates.
    out = [[Q(0) for j in range(4)] for i in range(4)]
    for (u, v), c in poly.items():
        for i in range(u + 1):
            for j in range(v + 1):
                out[i][j] += (
                    c
                    * comb(u, i)
                    * comb(v, j)
                    * g ** (u - i)
                    * p ** (v - j)
                    * r**i
                    * t**j
                )
    return out


def bern(poly):
    return [
        sum(
            poly[i][j] * Q(comb(u, i) * comb(v, j), comb(3, i) * comb(3, j))
            for i in range(u + 1)
            for j in range(v + 1)
        )
        for u in range(4)
        for v in range(4)
    ]


def bounds():
    for i in range(1, 11):
        for j in range(4, 8):
            if (i >= 8 and j == 4) or (i >= 10 and j == 5):
                continue
            a, b, c, h, k, l = GRID[12 * i + j]
            g0 = Q(2 * i + 1, 64)
            p0 = Q(2 * j + 1, 32)
            w = Q(1, 2048) if (i, j) == (1, 4) else Q(1, 512)
            d = {(0, 0): a - w, (1, 0): b, (0, 1): c, (2, 0): h, (1, 1): k, (0, 2): l}
            v = dict(d)
            v[0, 0] += g0 + p0 - Q(3, 4) - g0**2 / 4
            v[1, 0] += 1 - g0 / 2
            v[0, 1] += 1
            v[2, 0] -= Q(1, 4)
            K = {(0, 0): -Q(15, 2048)}
            for (u, y), a in d.items():
                for r, t, f in [(1, 1, 1), (1, 0, p0), (0, 1, g0), (0, 0, g0 * p0)]:
                    K[u + r, y + t] = K.get((u + r, y + t), 0) + 2 * a * f
            for poly in [v, K]:
                lwr = min(bern(coeffs(poly, -Q(1, 64), -Q(1, 32), Q(1, 32), Q(1, 16))))
                assert lwr > 0, (i, j, poly is K, lwr)


def groups():
    data = {"affine": [], "quadratic": [], "high": []}
    for p in [7, 6]:
        # H=P-g/2, where P ranges from 1/4 to 3/8.
        t = Q(1, 2 ** (p + 1))
        start = 31 if p == 7 else 30
        stop = 48 if p == 7 else 47
        assert Q(start, 128) <= Q(1, 4) - 2 * t and Q(stop, 128) >= Q(3, 8) - t
        for n in range(start, stop):
            shifted = n <= (32 if p == 7 else 34)
            proof(n, p, shifted)
            data["quadratic" if shifted else "affine"].append((n, p))
        for j in range(6, 8):
            data["high"].append((0, j, p))
    return data


def main():
    codes = dict(affine=axis(), quadratic=near(), high=high())
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--part", choices=[*codes, "algebra"])
    p.add_argument("--source", choices=list(codes))
    args = p.parse_args()
    if not __debug__ or args.jobs < 1:
        p.error("Enable assertions and use a positive worker count")
    for name, digest in [
        ("affine", "c2c9ce80b57f4019edeb3ba14f242147e6dcef3887af2969e143bdbced1cde5c"),
        (
            "quadratic",
            "0f6731439c936bd7e899e447db209f14092a882d06c608f9faeb75b486640d5a",
        ),
        ("high", "358108ebd61511a8110067e7bf4f7211527cc506412570114af955ed4efa96d7"),
    ]:
        if sha256(codes[name].encode()).hexdigest() != digest:
            raise RuntimeError("Review changed " + name + " solver")
    if args.source:
        print(codes[args.source], end="")
        return
    tiles = groups()
    bounds()
    print(
        "PASS rational coverage",
        {name: len(keys) for name, keys in tiles.items()},
        flush=True,
    )
    with TemporaryDirectory() as tmp:
        for name, keys in tiles.items():
            if args.part and args.part != name:
                continue
            exe = Path(tmp) / name
            src = exe.with_suffix(".cpp")
            src.write_text(codes[name])
            compile_cpp(src, exe)
            print(name, flush=True)
            core.replay(
                exe,
                keys,
                args.jobs,
                (
                    (lambda file, key: band.check(file, key, 1))
                    if name == "high"
                    else axis_check
                ),
            )


if __name__ == "__main__":
    main()
