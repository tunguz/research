"""Perpendicular repeated rays at spectrum (5,6,10), 0 <= k <= 1/4."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from math import isqrt
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from supports import supports
from low.traces import traces

Q = 10**6
TOP = F(1, 4)
SQUARED = TOP*(5-TOP)


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def root(q, upper=False):
    n = isqrt((q.numerator*Q*Q)//q.denominator)
    return F(n+int(upper), Q)


def scaled(q, upper=False):
    r = q*Q
    return -((-r.numerator)//r.denominator) if upper else r.numerator//r.denominator


def bounds(label):
    h0, h, g0, g, d, D = (F(t, 1000) for t in label)
    # Bound k first, then clip both couplings and the ordered diagonal gap.
    v = h0*h0+g0*g0
    V = h*h+g*g
    if v > SQUARED:
        return None
    k = max(F(0), F(5, 2)-root(F(25, 4)-v, True))
    K = min(TOP, 2-root(4-V))
    h = min(h, root(SQUARED-g0*g0, True))
    g = min(g, root(SQUARED-h0*h0, True))
    D = min(D, (1+K)/2-g0*g0/(5-K))
    if d > D:
        return None
    x, X = (11+k)/2+d, (11+K)/2+D
    y, Y = max(F(5), (11+k)/2-D), (11+K)/2-d
    w, W = 10-K, 10-k
    c = root((1+K)**2/4-d*d, True)
    L, B = 100-16*K, 100-15*k

    def plane(x0, x1, d0, d1, a0, a1, b1):
        # The signed imbalance reverses on the v plane.
        U0 = max(F(25), F(61, 2)+5*k+k*k/2+(11+(K if d0<0 else k))*d0+a0*a0)
        U1 = F(61, 2)+6*K+K*K/2+(11+(k if d1<0 else K))*d1+a1*a1
        J0 = (x0+w)*a0-c*b1
        J1 = (x1+W)*a1+c*b1
        E = c*b1
        row = (x0, W, U0, L, U1, B, a0, a1, E, J0, J1)
        upper = (1, 4, 5, 7, 8, 10)
        data = tuple(scaled(value, i in upper) for i, value in enumerate(row))
        return data + (0, 0, 0, 0), U1, J0, J1, E

    urow, U, J0, J1, E = plane(x, X, d, D, h0, h, g)
    vrow, Uv, _, M, _ = plane(y, Y, -D, -d, g0, g, h)
    C = (11+K)*c+h*g
    joint = dict(diag=(X,Y,w), offdiag=(h0,h,0,g,c),
                 diag2=(U,Uv,L), offdiag2=(J0,J1,E,M,C))
    params = dict(x=x, X=X, y=y, Y=Y, w=w, W=W, c=c, h=h, g=g,
                  d0=x*w-h*h, d1=X*W-h0*h0, m=W*c+h*g,
                  n0=max(F(0), x*g0-c*h), n1=X*g+c*h)
    return urow, vrow, joint, params


def table():
    """Check all elementary rectangles in (h,g) and merge their d intervals."""
    data = {}
    cuts = {0, 1090}
    for line in (HERE/"cells.txt").read_text().splitlines():
        row = tuple(map(int, line.split()))
        require(len(row) == 11 and row[:6] not in data and row[-1] > 0, "bad cell")
        h, H, g, G, d, D = row[:6]
        require(0 <= h < H <= 1090 and 0 <= g < G <= 1090 and 0 <= d < D <= 625,
                "invalid endpoints")
        cuts.update((h, H, g, G))
        data[row[:6]] = row[6:]
    cuts = sorted(cuts)
    for a, A in zip(cuts, cuts[1:]):
        for b, B in zip(cuts, cuts[1:]):
            if F(a*a+b*b, 1000**2) > SQUARED:
                continue
            intervals = sorted((d, D) for h, H, g, G, d, D in data
                               if h <= a and A <= H and g <= b and B <= G)
            right = 0
            for lo, hi in intervals:
                require(lo <= right, ("internal gap", a, A, b, B, right))
                right = max(right, hi)
            require(right == 625, ("uncovered upper endpoint", a, A, b, B))
    return data


def check(exe, item):
    label, (a, z, b, t, parts) = item
    caps = (a, z, b, t)
    first, _, joint, params = bounds(label)

    def run(row, data):
        result = subprocess.run([str(exe)], text=True, capture_output=True,
                                input=' '.join(map(str, (*row, *data))))
        require(result.returncode == 0, (label, result.stderr))
        return tuple(map(int, result.stdout.split()))

    local = run(first, (a, z))[0]
    # Bound the v-plane forms on the full cell by using the same cap
    # on every member of a finer partition of its g interval.
    lo, hi = label[2:4]

    def cut(i):
        return lo+(hi-lo)*i//parts

    for i in range(parts):
        sub = bounds((*label[:2], cut(i), cut(i+1), *label[4:]))
        if sub is not None:
            local += run(sub[1], (b, t))[0]
    extra = traces(caps, **joint)
    rows = supports(caps, **params)
    payload = [0, len(extra)]+[n for row in extra+rows for n in row]
    leaves, pure, _ = run(first, payload)
    print("PASS", label, "local", local, "joint", len(extra), "supports", len(rows),
          "final", leaves, "pointwise", pure, flush=True)
    return local, len(extra), len(rows), leaves, pure


def main():
    cells = table()
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/"cover"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        str(HERE.parent/"cover.cpp"), "-o", str(exe)], check=True)
        workers = max(1, int(os.environ.get("JOBS", min(10, os.cpu_count() or 1))))
        with ThreadPoolExecutor(workers) as pool:
            items = sorted(cells.items(), key=lambda x: -x[1][3])
            stats = list(pool.map(lambda item: check(exe, item), items))
    a, b, c, d, e = map(sum, zip(*stats))
    print(f"PASS {len(stats)} low cells, {a} local leaves, {b} joint rows, "
          f"{c} supports, {d} final leaves ({e} pointwise), 0 <= k <= 1/4")


if __name__ == "__main__":
    main()
