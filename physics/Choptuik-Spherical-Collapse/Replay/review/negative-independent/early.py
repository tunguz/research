"""Optical-time cover of the early joint trace. Standard library only."""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
from math import isqrt
from pathlib import Path
import argparse
import json
import lzma

HERE = Path(__file__).resolve().parent
TABLE = HERE.parents[1] / "output/verification/inputs/rt/RefAplusB.dat.xz"
XZ_HASH = "96ab2eec8410d1bf22d6f8256952c0c903b5f3b55080594c24ec0508f036fd11"
RT_HASH = "db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9"
S = 2**320
DEN = 2**651
EPS = S >> 277
ROWS = ((0, 470, 0, 202), (470, 490, 124, 178), (490, 500, 150, 169),
        (500, 510, 165, 162), (510, 520, 180, 155))


def require(claim, info):
    if not claim:
        raise ArithmeticError(info)


def ceil(n, d):
    return -((-n)//d)


@dataclass(frozen=True, slots=True)
class I:
    """Closed dyadic interval [a,b]/S."""
    a: int
    b: int

    @staticmethod
    def frac(n, d):
        return I((S*n)//d, ceil(S*n, d))

    def __add__(self, v):
        return I(self.a+v.a, self.b+v.b)

    def __sub__(self, v):
        return I(self.a-v.b, self.b-v.a)

    def __mul__(self, v):
        p = self.a*v.a, self.a*v.b, self.b*v.a, self.b*v.b
        return I(min(p) >> 320, -((-max(p)) >> 320))

    def __truediv__(self, v):
        require(v.b >= v.a > 0, "positive denominator")
        return I(min(S*self.a//v.a, S*self.a//v.b),
                 max(ceil(S*self.b, v.a), ceil(S*self.b, v.b)))

    def root(self):
        require(self.a >= 0, "real square root")
        return I(isqrt(S*self.a), isqrt(S*self.b)+1)

    def hull(self, v):
        return I(min(self.a, v.a), max(self.b, v.b))

    def pad(self, e):
        return I(self.a-e, self.b+e)

    def mag(self):
        return max(-self.a, self.b)

    def mig(self):
        return max(self.a, -self.b, 0)


ZERO = I(0, 0)
ONE = I(S, S)
TWO = I(2*S, 2*S)
ROOT2 = TWO.root()


def collapse(row, m, which):
    """Positive Fourier frequency m, pair of numerators for each endpoint."""
    pairs = row.split(b"),(")
    require(len(pairs) == 1350, "radial modes")
    re = im = rr = ri = dr = di = 0
    for n, token in enumerate(pairs):
        a, b = map(int, token.split(b","))
        if not (a or b):
            continue
        if m == 0:
            require(b == 0, "real constant")
        require((m & 1) == int(which == 4), "time parity")
        require(which != 1 or n & 1, "radial parity")
        w = (2 if m else 1)*(2 if n else 1)
        x, y = w*a, w*b
        re += x
        im += y
        if n & 1:
            x, y = -x, -y
        rr += x
        ri += y
        dr -= n*n*x
        di -= n*n*y
    return (re, im), (rr, ri), (dr, di)


def endpoints():
    packed = TABLE.read_bytes()
    require(sha256(packed).hexdigest() == XZ_HASH, "RT archive")
    data = lzma.decompress(packed)
    require(sha256(data).hexdigest() == RT_HASH, "RT table")
    lines = data.splitlines()
    require(len(lines) == 34 and
            lines[:3] == [b"mu_MultiField", b"DyadicQ", b"TwoExp -650"]
            and lines[4:6] == [b"MultiField", b"num_comp 4"], "RT header")
    key, nu = lines[3].split()
    require(key == b"coeff", "parameter")
    nu = int(nu)
    fields = {}
    for which in (1, 2, 4):
        at = 6+7*(which-1)
        require(lines[at:at+6] == [b"Field", b"TwoExp -650", b"off_m 0",
                                   b"off_n 0", b"num_m 450", b"num_n 1350"], "shape")
        line = lines[at+6]
        require(line[:3] == b"(((" and line[-3:] == b")))", "matrix")
        rows = line[3:-3].split(b")),((")
        require(len(rows) == 450, "time modes")
        fields[which] = [collapse(row, m, which) for m, row in enumerate(rows)]

    # All numerators below have denominator DEN. Suffix "x" is the
    # derivative in RT's radial argument evaluated at -1 before reflection.
    polys = {k: [] for k in ("A", "H", "G", "v", "vx", "vt", "cx", "ct")}
    for m in range(450):
        a = fields[1][m][0]
        b, c, cx = fields[2][m]
        _, v, vx = fields[4][m]
        for name in polys:
            def coord(i):
                u = nu if m == i == 0 else 0
                if name == "A":
                    return 2*u+a[i]-b[i]+c[i]
                if name == "H":
                    return 2*(u+c[i])
                if name == "G":
                    return 2*(u-b[i])
                if name == "v":
                    return 2*v[i]
                if name == "vx":
                    return 2*vx[i]
                if name == "cx":
                    return 2*cx[i]
                return (1 if i else -1)*m*(v if name == "vt" else c)[1-i]
            polys[name].append((coord(0), coord(1)))
    return I.frac(2*nu, DEN).pad(EPS), polys


def roots(n):
    """Enclose exp(2 pi i j/n), 0 <= j < n/2, by the real half-angle rules."""
    require(n >= 4 and not n & (n-1), "radix two")
    if n == 4:
        return [(ONE, ZERO), (ZERO, ONE)]
    old = roots(n//2)
    new = []
    for j in range(n//2):
        if j % 2 == 0:
            new.append(old[j//2])
        elif j < n//4:
            c = old[j][0]
            new.append((((ONE+c)/TWO).root(), ((ONE-c)/TWO).root()))
        else:
            x, y = new[n//2-j]
            new.append((ZERO-x, y))
    return new


def transform(poly, twiddle):
    """Positive-exponent DFT with zero extension; retain just the real part."""
    n = len(twiddle)*2
    require(len(poly) <= n, "DFT length")
    slots = [(ZERO, ZERO)]*n
    bits = n.bit_length()-1
    for k, (x, y) in enumerate(poly):
        j = int(format(k, f"0{bits}b")[::-1], 2)
        slots[j] = I.frac(x, DEN), I.frac(y, DEN)
    span = 1
    while span < n:
        step = n//(2*span)
        for j in range(span):
            c, s = twiddle[j*step]
            for i in range(j, n, 2*span):
                u, v = slots[i]
                x, y = slots[i+span]
                if x == ZERO and y == ZERO:
                    slots[i+span] = u, v
                else:
                    p, q = c*x-s*y, s*x+c*y
                    slots[i] = u+p, v+q
                    slots[i+span] = u-p, v-q
        span *= 2
    return [a for a, _ in slots]


def moment(poly, j):
    total = sum((abs(x)+abs(y))*m**j for m, (x, y) in enumerate(poly))
    return ceil(S*total, DEN*2**j)


def product_error(u, v, corr_u, corr_v, n):
    """Global chord error incl. endpoint field corrections to a product."""
    a, b, c = (moment(u, j) for j in range(3))
    p, q, r = (moment(v, j) for j in range(3))
    second = c*p + 2*b*q + a*r
    return ceil(32*second, S*n*n) + ceil(corr_u*p + corr_v*(a+corr_u), S)


def cells(nu, polys, n):
    twiddle = roots(n)
    samples = {k: transform(p, twiddle) for k, p in polys.items()}
    charge = {"A": 3, "H": 2, "G": 2, "v": 1,
              "vx": 180, "cx": 180, "vt": 2080, "ct": 2080}
    pads = {k: ceil(32*moment(p, 2), n*n) + EPS*charge[k] for k, p in polys.items()}
    pn = product_error(polys["A"], polys["A"], 3*EPS, 3*EPS, n)
    pd = product_error(polys["H"], polys["G"], 2*EPS, 2*EPS, n)
    require(nu.a > 0, "positive nu")

    def ratio(i):
        a = samples["A"][i]
        return (a*a)/(samples["H"][i]*samples["G"][i])

    left = ratio(0)
    for i in range(n//2):
        def span(name):
            return samples[name][i].hull(samples[name][i+1]).pad(pads[name])
        h, g, v = span("H"), span("G"), span("v")
        require(min(h.a, g.a, span("A").a) > 0, "metric floors")
        vh = span("vt")-TWO*nu*span("vx")
        ch = span("ct")-TWO*nu*(nu+span("cx"))
        q = (ZERO-v)/(ROOT2*h)
        Q = q - (vh-v*ch/h)/(ROOT2*h*h)
        right = ratio(i+1)
        r = left.hull(right)
        k = r.pad(ceil(S*pn+r.mag()*pd, (h*g).a))-ONE
        left = right
        # Distinct representation using the transport equation,
        # only as a consistency test, never to tighten the enclosure.
        alt = (g-nu-span("ct")/h)/g
        require(max(k.a, alt.a) <= min(k.b, alt.b), "mass formula consistency")
        yield k, q, Q, h, g


def strips(k, q, Q):
    require(0 <= k.a <= k.b and k.b*1000 < 520*S, "metric outside strip cover")
    require(q.mag()*1000 <= 340*S, "global q")
    out = []
    for i, (lo, hi, floor, cap) in enumerate(ROWS):
        if k.a*1000 <= hi*S and k.b*1000 >= lo*S:
            require(q.mig()*1000 >= floor*S, ("q floor", i))
            require(Q.mag()*1000 <= cap*S, ("Q cap", i))
            out.append(i)
    require(out, "uncovered k")
    return out


def down(x):
    return x*10**9//S


def up(x):
    return -down(-x)


def cover(n=8192):
    nu, polys = endpoints()
    kpad, qpad, Qpad = (ceil(S*j, 10**10) for j in (11000, 850, 1700))
    count, qmin, Qmax = [0]*len(ROWS), [S]*len(ROWS), [0]*len(ROWS)
    lo, hi, peak, hmin, gmin = S, 0, 0, S, S
    witness = sha256()
    for j, (k0, q0, Q0, h, g) in enumerate(cells(nu, polys, n), 1):
        k, q, Q = k0.pad(kpad), q0.pad(qpad), Q0.pad(Qpad)
        witness.update(f"{j} {k.a} {k.b} {q.a} {q.b} {Q.a} {Q.b}\n".encode("ascii"))
        for i in strips(k, q, Q):
            count[i] += 1
            qmin[i], Qmax[i] = min(qmin[i], q.mig()), max(Qmax[i], Q.mag())
        lo, hi = min(lo, k.a), max(hi, k.b)
        peak = max(peak, q.mag())
        hmin, gmin = min(hmin, h.a), min(gmin, g.a)
    require(j == n//2, "coverage")
    require(lo*100000 > 26958*S and hi*100000 < 50332*S, "published k range")
    return {
        "status": "PASS_CONDITIONAL_EARLY_EDGE",
        "input_sha256": RT_HASH,
        "RT_weighted_error": "2^-277",
        "matched_additions_k_q_Q": ["1.1e-6", "8.5e-8", "1.7e-7"],
        "precision": "2^-320",
        "half_period_cells": j,
        "padded_joint_intervals_sha256": witness.hexdigest(),
        "units": "10^-9 for integer bounds below",
        "min_nu_plus_c": down(hmin), "min_nu_minus_b": down(gmin),
        "k": [down(lo), up(hi)], "abs_q": up(peak), "abs_Q": up(max(Qmax)),
        "strips": [{"rule_per_1000": row, "cells": count[i],
                    "abs_q_min": down(qmin[i]) if count[i] else None,
                    "abs_Q_max": up(Qmax[i]) if count[i] else None}
                   for i, row in enumerate(ROWS)]}


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--issue", action="store_true", help="write early.json")
    args.add_argument("--check", action="store_true", help="compare to early.json after computing")
    args.add_argument("--double", action="store_true", help="repeat with twice as many cells")
    options = args.parse_args()
    require(not (options.check and options.issue), "choose issue or check")
    require(not (options.double and (options.issue or options.check)), "double only prints")
    text = json.dumps(cover(16384 if options.double else 8192), indent=2) + "\n"
    path = HERE / "early.json"
    if options.check:
        require(path.read_bytes() == text.encode("ascii"), "certificate mismatch")
    if options.issue:
        path.write_bytes(text.encode("ascii"))
    print(text, end="")
