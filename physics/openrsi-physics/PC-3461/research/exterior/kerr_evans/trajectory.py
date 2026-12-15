"""Produce untrusted polynomial witnesses for the direct Lean error proof.

All arrays are integer coefficients in ascending powers, stored in units of
2^-416. Midpoints are deliberately used in this file. Neither the solver nor
the arithmetic used to produce a witness is part of the Lean proof.
"""
import argparse
import json
from pathlib import Path
from zlib import compress

from evans import (
    I, M, R, basis, block, convolution, ctx, shift, system, weighted,
)
from lean_boxes import RATES

SCALE = 2**416
LENGTH = 232
ROOT = Path(__file__).resolve().parents[3] / "lean" / "evans_data"


def initial(lam, inner, step, sys):
    """Formal polynomial at the singular endpoint."""
    f, b, s, tt = sys
    f, a = weighted(f, step), weighted(b, step)
    if not inner:
        c = [s.inv() * basis(tt)]
        for n in range(1, 126):
            r = convolution(a, c, n, 1) - sum(
                (c[n-j] * (f[j]*(n-j)) for j in range(1, min(n+1, len(f)))),
                M(20, 5),
            )
            c.append((I + b[0]/(n+2)) * r/n)
        return c
    k = lam * (R(2793)/16900).sqrt()
    ell = b[0]/k + I
    z = ell * ell * ell * ell
    p = z * (I + ell)/2
    w = (p - b[0]).inv() * (I-p)
    c = [block(p, range(20), [4, 5, 6, 8, 9])]
    for n in range(1, 181):
        r = convolution(a, c, n, 1) - sum(
            (c[n-1-j] * (step*f[j]*(n-1-j)) for j in range(min(n, len(f)))),
            M(20, 5),
        )
        u = w * r
        c.append(u)
        r = convolution(a, c, n+1, 1) - sum(
            (c[n-j] * (step*f[j]*(n-j)) for j in range(1, min(n+1, len(f)))),
            M(20, 5),
        )
        c[-1] = u + p*r/(n*step)
    return c


def expand(f, b, x, h, y0, n):
    """Ordinary Taylor solve, centred at x with step h."""
    g = shift(f, x, h)
    a = [v*h/g[0] for v in shift(b, x, h)]
    g = [u/g[0] for u in g]
    c = [y0.mid()]
    for i in range(1, n+1):
        q = convolution(a, c, i-1)
        for j in range(1, min(i, len(g))):
            q -= c[i-j]*((i-j)*g[j])
        c.append((q/i).mid())
    return c


def integer(x):
    return int((x.mid()*SCALE).floor().unique_fmpz())


def trajectory(side, upper):
    inner = side == "inner"
    k = 18 if inner else 6
    ctx.prec = 1250 if inner else 650
    lam = R(RATES[upper]) / (R(19)/14).sqrt()
    sys = system(lam, inner)
    f, b, _, _ = sys
    f = [R(0), R(0)] + f
    b = b if inner else [M(20, 20)] + b
    data = dict(
        g=[integer(x) for x in f],
        a=[[[integer(x[i, j]) for x in b] + [0]*(20-len(b))
            for j in range(20)] for i in range(20)],
        pieces=[],
    )

    def save(c, m, center):
        p = [[[integer(q[i, j]) for q in c] + [0]*(LENGTH-len(c))
              for i in range(20)] for j in range(5)]
        data["pieces"].append(dict(p=p, m=m, c=center))
        return sum(c, M(20, 5)).mid()

    end = save(initial(lam, inner, R(1)/2**k, sys), 2**k, 0)
    for i in range(k, 0, -1):
        h = R(1)/2**(i+1)
        order = (900 if i == k else 500) if i >= 17 else 300
        mid = sum(expand(f, b, 2*h, h/2, end, order), M(20, 5)).mid()
        mid = sum(expand(f, b, 5*h/2, h/2, mid, order), M(20, 5)).mid()
        end = save(expand(f, b, 3*h, h, mid, LENGTH-1), 2**(i+1), 3)
    return data


def diagnose(data):
    """Packed integer test serving only as a preflight for kernel replay."""
    radix = 2**1536
    unit = (radix**256-1)//(radix-1)
    gap = 0
    maxdefect = 0
    prev = None
    for piece in data["pieces"]:
        m, c = piece["m"], piece["c"]

        def evaluate(poly, z):
            s = 0
            for a in reversed(poly):
                s = s*z + a
            return s

        def shift_int(poly):
            return evaluate([v*m**(20-j) for j, v in enumerate(poly)], c+radix)

        ms = [[shift_int(a) for a in row] for row in data["a"]]
        gs = shift_int(data["g"]) * m
        for p in piece["p"]:
            y = [evaluate(row, radix) for row in p]
            for i, row in enumerate(p):
                dy = evaluate([j*v for j, v in enumerate(row) if j], radix)
                val = sum(r*t for r, t in zip(ms[i], y)) - gs*dy
                if max(map(abs, row)) >= 2**448:
                    raise ArithmeticError("oversized input")
                cap = 2**510 * m**20
                v = val + cap*unit
                low = v & ((radix**256)-1)
                if v != low or low & ((2*cap-1)*unit) != low:
                    raise ArithmeticError(("packed residual", c, m, i))
                raw = low.to_bytes(49152, "little")
                maxdefect = max(maxdefect, max(
                    abs(int.from_bytes(t, "little")-cap)
                    for t in [raw[i:i+192]
                              for i in range(0, 49152, 192)]
                ) / (m**20*SCALE**2))
        if prev is not None:
            gap = max(gap, max(abs(sum(r)-evaluate(s, -1))
                         for p, q in zip(prev,piece["p"]) for r,s in zip(p,q)))
        prev = piece["p"]
    print("max coefficient defect", maxdefect, "max gap", gap/SCALE, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--side", choices=("inner", "outer"))
    parser.add_argument("--rate", type=int, choices=(0, 1))
    parser.add_argument("--out", type=Path, default=ROOT)
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    for s in [args.side] if args.side else ["inner", "outer"]:
        for i in [args.rate] if args.rate is not None else [0, 1]:
            d = trajectory(s, i)
            f = args.out / f"{s}{i}.json.z"
            f.write_bytes(compress(json.dumps(d, separators=(",", ":")).encode(), level=6))
            print(f.name, len(d["pieces"]), "polynomials per component", flush=True)
            diagnose(d)
