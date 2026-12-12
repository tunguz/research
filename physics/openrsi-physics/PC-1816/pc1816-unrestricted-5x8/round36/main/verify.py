"""Spectra within 1/50 of (5,6,10) at determinant 300, 1/4 <= reference k <= 3/5."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from itertools import product
from math import isqrt
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from supports import supports, require
from low.traces import traces

Q = 10**6
EPS = F(1, 50)
DOMAIN = (1625, 1625, 800)  # upper bounds on h, g, d in thousandths


def root(a, up=False):
    return F(isqrt(a.numerator*Q*Q//a.denominator) + int(up), Q)


def bounds(cell, side=0):
    """Return None only for a certified empty cell. Upper endpoints use capitals."""
    h, H, g, G, d, D = [F(n, 1000) for n in cell]
    require(0 <= h <= H and 0 <= g <= G and 0 <= d <= D, "unordered box")
    # Through the interlacing cuts all entries belong to the reference G0.
    v, V = h*h+g*g, H*H+G*G
    k0, K0 = F(1, 4), F(3, 5)
    if v > K0*(5-K0) or V < k0*(4-k0):
        return None
    k = max(k0, F(5, 2)-root(F(25, 4)-v, True))
    K = min(K0, 2-root(4-min(4, V)))
    if K < k:
        return None
    h2, g2 = max(h*h, k*(4-k)-G*G), max(g*g, k*(4-k)-H*H)
    H2, G2 = min(H*H, K*(5-K)-g2), min(G*G, K*(5-K)-h2)
    if h2 > H2 or g2 > G2:
        return None
    V = min(V, K*(5-K))
    # Interlacing of each 2 by 2 compression with eigenvalues 5, 6, 10.
    D = min(D, (1+K)/2-g2/(5-k), (1-k)/2+H2/(4-K), (9-k)/2-h2/K)
    d = max(d, h2/(5-k)-(1+K)/2, -(1-k)/2-G2/(4-K))
    if D < d:
        return None
    c = root(((1+K)/2)**2 - d*d, True)
    if side:
        h2, H2, g2, G2 = g2, G2, h2, H2
        d, D = -D, -d
    h, H, g, G = root(h2), root(H2, True), root(g2), root(G2, True)
    w, W = 10-K, 10-k
    x, X = max(F(5), (11+k)/2+d), (11+K)/2+D
    y, Y = max(F(5), (11+k)/2-D), (11+K)/2-d
    e = EPS
    # The determinant constraint gives |delta_1+delta_2| <= b*e.
    b = (40+21*e+e*e)/60

    def diagonal(x, X, d, D, h2, H2, g2, G2):
        # bot, top enclose the top weight. l1, l2 bound the other weights below.
        kd = (K if d < 0 else k)*d
        KD = (k if D < 0 else K)*D
        top = min(K/4, (H2+K*(1+K)/2+KD)/20, (K*(9-K)/2+KD-g2)/20)
        bot = max(F(0), (k*(9-k)/2+kd-G2)/20, (h2-F(1,8)+kd)/20)
        l1, l2 = max(0, 6-X+4*bot), max(0, x-5-5*top)
        shift = e*(1-(2-b)*min(l1,l2))
        shift2 = e*(2*X-(2-b)*min(10*l1,12*l2))
        low = max(F(25), F(61,2)+5*k+k*k/2+11*d+kd+h2,
                  F(61,2)+k*(20-k)/2+11*d+kd-G2)
        high = min(F(61,2)+6*K+K*K/2+11*D+KD+H2,
                   F(61,2)+K*(20-K)/2+11*D+KD-g2)
        return x-shift, X+shift, low-shift2, high+shift2+e*e

    x, X, u0, U0 = diagonal(x, X, d, D, h2, H2, g2, G2)
    y, Y, v0, V0 = diagonal(y, Y, -D, -d, g2, G2, h2, H2)
    delta = e*root(K, True)
    h, H, g, G = max(F(0), h-delta), H+delta, max(F(0), g-delta), G+delta
    c += e
    w, W = w-e, W+e
    # Disk from the characteristic polynomial at the perpendicular diagonal.
    a = 4/(4-K-2*e)
    overall = min(H*H+G*G, (root(V, True)+delta)**2)
    r1 = (F(1, 2)+e)*root(overall+(a-1)*G*G, True)
    r2 = (F(1, 2)+e)*root(overall+(a-1)*H*H, True)

    def plane(x, U, A, d, D, h, H, G, r):
        jl = max((F(31, 2)-2*e)*h-r, ((31-K)/2+d-2*e)*h-c*G)
        ju = min((F(31, 2)+2*e)*H+r, ((31-k)/2+D+2*e)*H+c*G)
        err = min((F(1, 2)+e)*root(a, True), c)*G
        return (x, W, U, 100-16*K-20*e+e*e, A,
                100-15*k+(20+e)*e, h, H, err, jl, ju)

    u = plane(x, u0, U0, d, D, h, H, G, r1)
    v = plane(y, v0, V0, -D, -d, g, G, H, r2)
    # adj(G) = 300 G^(-1) differs from adj(G0) by at most ec.
    ec = 60*e/(5-e)
    d0, d1 = max(50-5*K-ec, x*w-H*H), min(60+ec,X*W-h*h)
    m = min(c*W+H*G, 5+F(5,2)*K+ec)
    n0 = max(0, x*g-c*H, (F(11,2)-e)*g-r2)
    n1 = min(X*G+c*H, (F(11,2)+e)*G+r2)
    params = dict(x=x, X=X, y=y, Y=Y, w=w, W=W, c=c, h=H, g=G,
                  d0=d0, d1=d1, m=m, n0=n0, n1=n1)
    C = min((11+K+2*e)*c+H*G,
            root(max((11-15*k)**2, (11-16*K)**2)/4+176*K, True)+(11+K+e)*e)
    joint = dict(diag=(X,Y,w), offdiag=(h,H,0,G,c), diag2=(u[4],v[4],u[3]),
                 offdiag2=(*u[9:11],u[8],(F(31,2)+2*e)*G+r2,C))
    return u, v, params, joint


def table():
    cells = {}
    for line in (HERE/"cells.txt").read_text().splitlines():
        row = tuple(map(int, line.split()))
        key = row[:6]
        require(len(row) == 13 and key not in cells and row[6] in (0, 1), "bad row")
        require(all(0 <= key[2*i] < key[2*i+1] <= limit
                    for i, limit in enumerate(DOMAIN)), "bad endpoints")
        require(bounds(key) is not None, ("empty archive cell", key))
        cells[key] = row[6:]

    # Sweep every closed elementary rectangle. No omitted slab is allowed
    # unless the same exact interval tests prove that it contains no state.
    def segments(i):
        cuts = sorted({0, DOMAIN[i]} | {k[j] for k in cells for j in (2*i, 2*i+1)})
        return list(zip(cuts, cuts[1:]))

    covered = empty = 0
    for (h, H), (g, G) in product(segments(0), segments(1)):
        slabs = [(e, E) for a, A, b, B, e, E in cells if a <= h < H <= A and b <= g < G <= B]
        for d, D in segments(2):
            if any(e <= d < D <= E for e, E in slabs):
                covered += 1
            else:
                gap = (h, H, g, G, d, D)
                require(bounds(gap) is None, ("gap", gap))
                empty += 1
    print(f"PASS middle partition, {covered} covered and {empty} empty subboxes", flush=True)
    return cells


def subdivisions(cell, i, parts):
    lo, hi = cell[2*i:2*i+2]
    require(1 <= parts <= hi-lo, "invalid subdivision")
    cuts = [lo+(hi-lo)*j//parts for j in range(parts+1)]
    for a, b in zip(cuts, cuts[1:]):
        yield (*cell[:2*i], a, b, *cell[2*i+2:])


def check(exe, item):
    cell, (side, a, z, n, b, t, m) = item

    def run(plane, payload):
        upper = (1, 4, 5, 7, 8, 10)
        data = [-(-q*Q//1) if i in upper else q*Q//1 for i, q in enumerate(plane)]
        data.extend((0, 0, 0, 0))
        data.extend(payload)
        proc = subprocess.run([str(exe)], input=' '.join(map(str, data)),
                              text=True, capture_output=True)
        require(proc.returncode == 0, (cell, proc.stderr))
        return tuple(map(int, proc.stdout.split()))

    first, _, params, joint = bounds(cell, side)
    local, extra, rows = 0, [], []
    if any((a, z, n, b, t, m)):
        for i, (alpha, radius, parts) in enumerate(((a, z, n), (b, t, m))):
            require(0 < alpha < 100 and 0 <= radius <= 100, "invalid cap")
            for piece in subdivisions(cell, i, parts):
                result = bounds(piece, i)
                if result is not None:
                    local += run(result[0], (alpha, radius))[0]
        caps = (b, t, a, z) if side else (a, z, b, t)
        rows = supports(caps, **params)
        extra = traces(caps, **joint)
    payload = [0, len(extra)]+[j for row in extra+rows for j in row]
    leaves, pure, _ = run(first, payload)
    print("PASS", cell, "side", side, "local", local, "joint", len(extra),
          "supports", len(rows), "final", leaves, "pointwise", pure, flush=True)
    return int(bool(rows)), local, len(extra), len(rows), leaves, pure


def main():
    cells = table()
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/"cover"
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17", "-DFAST",
                        str(HERE.parent/"cover.cpp"), "-o", str(exe)], check=True)
        jobs = max(1, int(os.environ.get("JOBS", min(10, os.cpu_count() or 1))))
        # Process narrow, low-imbalance cells first to balance worker loads.
        items = sorted(cells.items(), key=lambda row: (row[0][4], abs(row[0][0]-row[0][2])))
        with ThreadPoolExecutor(jobs) as pool:
            stats = list(pool.map(lambda item: check(exe, item), items))
    joint, a, b, c, d, e = map(sum, zip(*stats))
    print(f"PASS {len(stats)} middle cells ({joint} coupled), {a} local leaves, "
          f"{b} joint rows, {c} supports, {d} final leaves ({e} pointwise), 1/4 <= k <= 3/5, epsilon={EPS}")


if __name__ == "__main__":
    main()
