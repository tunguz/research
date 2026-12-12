"""Integer SOS replay for the variable-marginal version. See STATES.md."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import isqrt, lcm
from pathlib import Path
import gzip, json, sys
from verify import (
    parse,
    packed,
    rev,
    canonical,
    flux,
    determinant,
    product,
    multipliers,
    square_list,
    read_int,
    need,
    EDGE,
    ALL,
)


def edge(i, j):
    return EDGE[i, j] if i != j else 0


def scale(i, j):
    return 1 if i != j else 3


@lru_cache(None)
def full_sum(m):
    e = []
    for xy in EDGE:
        e.extend([xy] * (m % 16))
        m //= 16
    need(not m and len(e) <= 14 and not any(flux(e)), "bad symmetric monomial")
    return tuple(Counter(canonical(sum(g[a] for a in e))[0] for g in ALL).items())


def swap23(i):
    return (0, 1, 3, 2)[i]


def read_row(row):
    for code, i, j, value in row:
        e = parse(code)
        read_int(i)
        read_int(j)
        read_int(value)
        need(
            0 <= i <= 3 and 0 <= j <= 3 and all(x < 3 and y < 3 for x, y in e),
            "bad conditional index",
        )
        yield e, i, j, value


def conditional(rows, tag):
    # Average the first term over variable 2, the second over variable 3.
    out = Counter()
    for row in rows:
        v = []
        for e, i, j, a in read_row(row):
            need((i == 3) == (tag == "B") and (j == 3) == (tag != "R"), "shape")
            left = sum(x == 2 for x, y in e) + (j == 2)
            right = sum(y == 2 for x, y in e) + (i == 2)
            need(
                left == right and left <= 1,
                "conditional term must be affine in projector",
            )
            need(2 * len(e) + (i != 3) + (j != 3) <= 14, "degree")
            e3 = tuple((swap23(x), swap23(y)) for x, y in e)
            v.append((packed(rev(e)), packed(e3), i, j, a))
        for x, _, i, j, a in v:
            for _, y, k, l, b in v:
                t = x + y
                c = a * b
                if i != 3:
                    r = swap23(k)
                    t += edge(i, r)
                    c *= scale(i, r)
                if j != 3:
                    r = swap23(l)
                    t += edge(r, j)
                    c *= scale(r, j)
                out[t] += c
    return out


def matrix_rows(rows, high, K):
    # Three times the squared norm of traceless(Y)+t(3G-I), with
    # tr((3G-I)^2) replaced by a rational upper bound.
    p = Counter()
    H = K * high
    need(H.denominator == 1, "scale")
    for row in rows:
        v = []
        for e, i, j, a in read_row(row):
            need(len(e) <= 6 and (i == 3) == (j == 3), "matrix row")
            v.append((packed(rev(e)), packed(e), i, j, a))
        for x, _, i, j, a in v:
            for _, y, k, l, b in v:
                m = x + y
                c = a * b
                if i == k == 3:
                    p[m] += 3 * H.numerator * c
                elif i == 3:
                    p[m + edge(l, 3) + edge(3, k)] += 3 * c * K
                    p[m + edge(l, k)] -= 3 * c * K * scale(l, k)
                elif k == 3:
                    p[m + edge(i, 3) + edge(3, j)] += 3 * c * K
                    p[m + edge(i, j)] -= 3 * c * K * scale(i, j)
                else:
                    p[m + edge(i, k) + edge(l, j)] += (
                        3 * c * K * scale(i, k) * scale(l, j)
                    )
                    p[m + edge(i, j) + edge(l, k)] -= c * K * scale(i, j) * scale(l, k)
    return p


U = edge(0, 1) + edge(1, 0)
V = edge(2, 3) + edge(3, 2)
W = edge(0, 1) + edge(1, 2) + edge(2, 0)


def spectral(cone, lo, hi, K):
    s = {0: -3, U: 1}
    ss = product(s, {0: -3, V: 1})
    b = Fraction(1 + isqrt((K * K * hi) // 6), K)
    need(b * b >= hi / 6, "third trace bound")
    t = {0: 6, U: -3, W: 1}
    out = Counter()
    for tag, extra, idx, rows in cone:
        for coeff in rows:
            a = list(map(read_int, coeff))
            if tag == "X":
                need(len(a) == 2, "scalar square")
                out.update(
                    product(
                        {0: a[0] - 3 * a[1], U: a[1]}, {0: a[0] - 3 * a[1], V: a[1]}
                    )
                )
            elif tag in ("L", "J") or (tag == "I" and extra):
                if tag == "I":
                    need(extra in ([0], [1]) and idx in (0, 1), "power multiplier")
                    start = extra[0]
                    positive = idx == 0
                else:
                    need(len(a) == 1, "bound multiplier")
                    start = 0
                    positive = tag == "L"
                factor = {0: -3 - lo, V: 1} if positive else {0: 3 + hi, V: -1}
                need(start + 2 * (len(a) - 1) <= 6, "power degree")
                for i, x in enumerate(a):
                    for j, y in enumerate(a):
                        out.update(product({(start + i + j) * U: x * y}, factor))
            elif tag == "I":
                need(len(a) == 1 and idx in (0, 1, 2), "spectrum constraint")
                if idx == 0:
                    out.update(
                        product(
                            {0: a[0] ** 2},
                            product({0: -3 - lo, U: 1}, {0: 3 + hi, V: -1}),
                        )
                    )
                else:
                    out.update(product({0: a[0] ** 2 * b}, s))
                    out.update(product({0: a[0] ** 2 * (1 if idx == 1 else -1)}, t))
            else:
                raise ValueError(tag)
    result = Counter()
    for x, a in out.items():
        c = Fraction(a * K)
        need(c.denominator == 1, "spectral scale")
        result[x] = c.numerator
    return result


def compute(data, verbose=True):
    lo = Fraction(*map(read_int, data["lo"]))
    hi = Fraction(*map(read_int, data["hi"]))
    need(0 <= lo <= hi, "range")
    K = 10**15 * lcm(lo.denominator, hi.denominator) ** 2
    den = read_int(data["den"]) ** 2 * K
    need(den > 0, "denominator")
    raw = Counter()
    common = spectral(data["cone"], lo, hi, K)
    tags = multipliers()
    count = 0
    for tag, rows in data["squares"]:
        count += len(rows)
        if tag in tags:
            p, d = tags[tag]
            raw.update(product(p, square_list(rows, d + 1)))
        elif tag in ("B", "V", "R"):
            common.update({x: K * c for x, c in conditional(rows, tag).items()})
        elif tag == "F":
            common.update(matrix_rows(rows, hi, K))
        else:
            raise ValueError(tag)
    det = determinant()
    for code, a in data["determinants"]:
        e = parse(code)
        need(len(e) <= 10 and not any(flux(e)), "determinant degree")
        raw.subtract(product(det, {packed(e): read_int(a)}))
    reduced = Counter()
    for m, v in raw.items():
        reduced[canonical(m)[0]] += K * v
    for m, v in common.items():
        for r, w in full_sum(m):
            reduced[r] += v * w
    const = reduced[0]
    tail = sum(abs(a) * 3 ** canonical(m)[1] for m, a in reduced.items() if m)
    if verbose:
        print(
            "Range",
            lo,
            hi,
            "rows",
            count,
            "constant",
            float(Fraction(const, den)),
            "tail",
            float(Fraction(tail, den)),
            flush=True,
        )
    return lo, hi, const, tail


def verify(path):
    with gzip.open(path, "rt") as f:
        data = json.load(f)
    lo, hi, c, t = compute(data)
    need(c + t < 0, "nonnegative result")
    return lo, hi


def main():
    certs = sorted((Path(__file__).resolve().parent / "all_states").glob("*.json.gz"))
    top = Fraction(0)
    for cert in certs:
        lo, hi = verify(cert)
        need(lo <= top and hi > top, "gap or out-of-order certificate")
        top = hi
    need(top >= 6, "incomplete coverage")
    print("PASS", len(certs), "certificates cover 0 through 6")


if __name__ == "__main__":
    main()
