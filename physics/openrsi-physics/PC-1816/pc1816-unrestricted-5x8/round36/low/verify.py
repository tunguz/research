"""Spectral neighborhood of (5,6,10) with perpendicular repeated rays, 0 <= k <= 1/4."""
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
EPS = F(1, 50)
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
    e = EPS
    r = (40+21*e+e*e)/60
    # The reference top eigenray has total repeated-coordinate weight s<=K/4.
    err = 2*e*root(K/4, True)
    w, W = 10-K-e, 10-k+e
    c = root((1+K)**2/4-d*d, True)+e
    L, B = 100-16*K-(20+e)*e, 100-15*k+(20+e)*e

    def plane(d0, d1, a0, a1, b0, b1):
        x0, x1 = max(F(5), (11+k)/2+d0), (11+K)/2+d1
        # The signed imbalance reverses on the v plane.
        m0 = (K if d0 < 0 else k)*d0
        m1 = (k if d1 < 0 else K)*d1
        U0 = max(F(25), F(61, 2)+5*k+k*k/2+a0*a0+11*d0+m0,
                 F(61, 2)+10*k-k*k/2-b1*b1+11*d0+m0)
        U1 = min(F(61, 2)+6*K+K*K/2+a1*a1+11*d1+m1,
                 F(61, 2)+10*K-K*K/2-b0*b0+11*d1+m1)
        # Lower bounds on the first two spectral weights of this coordinate.
        top = min(K/4, (a1*a1+K/2+K*K/2+m1)/20)
        w1, w2 = max(0, 6-x1), max(0, x0-5-5*top)
        shift = e*(1-(2-r)*min(w1, w2))
        shift2 = e*(2*x1+e-(2-r)*min(10*w1, 12*w2))
        x0, x1 = x0-shift, x1+shift
        U0, U1 = U0-shift2, U1+shift2
        a0, a1 = max(F(0), a0-err), a1+err
        J0 = (x0+w)*a0-c*(b1+err)
        J1 = (x1+W)*a1+c*(b1+err)
        E = c*(b1+err)
        row = (x0, W, U0, L, U1, B, a0, a1, E, J0, J1)
        upper = (1, 4, 5, 7, 8, 10)
        data = tuple(scaled(value, i in upper) for i, value in enumerate(row))
        return data+(0, 0, 0, 0), row

    urow, u = plane(d, D, h0, h, g0, g)
    vrow, v = plane(-D, -d, g0, g, h0, h)
    x, y, U, Uv = u[0], v[0], u[4], v[4]
    h0, h, E, J0, J1 = u[6:]
    g0, g, M = v[6], v[7], v[10]
    X, Y = (11+K)/2+D+e, (11+K)/2-d+e
    C = (11+K+(r+K/2)*e)*c+h*g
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
        require(len(row) == 12 and row[:6] not in data, "bad cell")
        h, H, g, G, d, D = row[:6]
        require(0 <= h < H <= 1090 and 0 <= g < G <= 1090 and 0 <= d < D <= 625,
                "invalid endpoints")
        require(1 <= row[10] <= H-h and 1 <= row[11] <= G-g, "invalid subdivision")
        a, z, b, t = row[6:10]
        require(0 < a < 100 and 0 < b < 100 and 0 <= z <= 100 and 0 <= t <= 100,
                "invalid cap")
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
    label, (a, z, b, t, nu, nv) = item
    caps = (a, z, b, t)
    first, _, joint, params = bounds(label)

    def run(row, data):
        result = subprocess.run([str(exe)], text=True, capture_output=True,
                                input=' '.join(map(str, (*row, *data))))
        require(result.returncode == 0, (label, result.stderr))
        return tuple(map(int, result.stdout.split()))

    # Check each cap on a closed subdivision along its own coupling.
    # Retain the full cell and both fixed caps for every combined test.
    local = 0
    for side, (cap, parts) in enumerate((((a, z), nu), ((b, t), nv))):
        pos = 2*side
        lo, hi = label[pos:pos+2]
        for i in range(parts):
            cuts = tuple(lo+(hi-lo)*j//parts for j in (i, i+1))
            sub = bounds(label[:pos]+cuts+label[pos+2:])
            if sub is not None:
                local += run(sub[side], cap)[0]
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
          f"{c} supports, {d} final leaves ({e} pointwise), 0 <= k <= 1/4, epsilon={EPS}")


if __name__ == "__main__":
    main()
