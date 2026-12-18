"""Core of the certified upper-part computation: ctypes wrapper of up_shoot.cpp and the
parametric Krawczyk test on one box.

Unknowns (as in ../../depth-experiments-2026-12-17/exp2_core.py):
    X = (gL, uL, aL, eL, gR, uR, aR, c),  eR = c * eL,
equations
    F(X; K) = (QL-QR, Q'L+Q'R, GL-GR, G'L+G'R, YL - c YR, wL + c wR, K(zL) - K) = 0,
with the half-shots of ODD_PEAKS.md section 1 on the fixed volume interval [-1, 1].

A "box" fixes one coordinate j of X to an interval S (the chart parameter) and K to an interval;
the other seven coordinates range over a box Y.  The Krawczyk image
    yc - C [F(yc; sc, Kc) + D_j F (S - sc) - e7 (K - Kc)] + (I - C D_y F(Y x S)) (Y - yc)
is computed in outward-rounded interval arithmetic by up_shoot.cpp.  If it lies in the interior of Y,
then for every (s, K) in S x [K] there is exactly one solution in Y (CERTIFIED).

The shared library is compiled into the scratch directory given by the environment variable
UP_SCRATCH (required; it must be outside the repository).
"""
import ctypes
import hashlib
import os
import pathlib
import subprocess

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
SRC = HERE / "up_shoot.cpp"
N_DEFAULT = 30


def scratch():
    d = os.environ.get("UP_SCRATCH")
    if not d:
        raise SystemExit("set UP_SCRATCH to a folder outside the repository")
    p = pathlib.Path(d).resolve()
    p.mkdir(parents=True, exist_ok=True)
    return p


_lib = None


def lib():
    global _lib
    if _lib is not None:
        return _lib
    code = SRC.read_bytes()
    tag = hashlib.sha1(code).hexdigest()[:10]
    so = scratch() / f"up_shoot_{tag}.so"
    if not so.exists():
        tmp = so.with_suffix(f".{os.getpid()}.tmp")
        subprocess.run(["clang++", "-O2", "-std=c++17", "-ffp-contract=off", "-fno-fast-math", "-fPIC",
                        "-shared", str(SRC), "-o", str(tmp)], check=True)
        os.replace(tmp, so)
    L = ctypes.CDLL(str(so))
    dp = ctypes.POINTER(ctypes.c_double)
    ip = ctypes.POINTER(ctypes.c_int)
    L.half_shot.argtypes = [dp, dp, ctypes.c_int, ctypes.c_int, dp, ctypes.c_int, dp, dp, ip]
    L.half_shot.restype = ctypes.c_int
    L.half_plan.argtypes = [dp, dp, ctypes.c_int, ctypes.c_double, ctypes.c_double, dp, ctypes.c_int, ip]
    L.half_plan.restype = ctypes.c_int
    L.glue_eval.argtypes = [dp, dp, ctypes.c_double, ctypes.c_double, ctypes.c_int, ctypes.c_int, dp,
                            ctypes.c_int, dp, ctypes.c_int, dp, dp, dp, dp, ip, ip]
    L.glue_eval.restype = ctypes.c_int
    L.kvalue.argtypes = [dp, dp, dp, dp]
    L.kvalue.restype = ctypes.c_int
    L.krawczyk.argtypes = [ctypes.c_int, dp, ctypes.c_double, ctypes.c_double, ctypes.c_double,
                           ctypes.c_double, ctypes.c_double, dp, dp, dp, dp, dp, dp, dp, dp, dp, dp, dp]
    L.krawczyk.restype = ctypes.c_int
    L.ms_eval.argtypes = [ctypes.c_int, dp, dp, ctypes.c_double, ctypes.c_double, ctypes.c_int, ctypes.c_int, dp,
                          ctypes.c_int, dp, ctypes.c_int, dp, dp, dp, dp, ip, ip]
    L.ms_eval.restype = ctypes.c_int
    L.ms_krawczyk.argtypes = [ctypes.c_int, ctypes.c_int, dp, dp, dp, dp, dp, ctypes.c_double, ctypes.c_double,
                              ctypes.c_double, ctypes.c_double, ctypes.c_double, dp, dp, dp, dp, dp, dp,
                              ctypes.c_int, dp, ctypes.c_int, dp, dp]
    L.ms_krawczyk.restype = ctypes.c_int
    L.ms_krawczyk2.argtypes = [ctypes.c_int, ip, dp, dp, dp, dp, dp, dp, dp, dp, dp, dp, dp, dp, dp]
    L.ms_krawczyk2.restype = ctypes.c_int
    L.set_axis_degree.argtypes = [ctypes.c_int]
    L.set_axis_degree.restype = None
    L.ms_nodes.argtypes = [dp, ctypes.c_int, ctypes.c_int, dp, dp]
    L.ms_nodes.restype = ctypes.c_int
    _lib = L
    return L


def P(a):
    return np.ascontiguousarray(a, dtype=float).ctypes.data_as(ctypes.POINTER(ctypes.c_double))


def arr(a):
    return np.ascontiguousarray(a, dtype=float)


def plan(z, N=N_DEFAULT, hmax=0.5, tol=1e-19):
    """Untrusted mesh choice for a half shot from axis data z (point).  Returns dyadic steps."""
    L = lib()
    z = arr(z)
    out = np.zeros(4096)
    nu = ctypes.c_int(0)
    st = L.half_plan(P(z), P(z), N, hmax, tol, P(out), 4096, ctypes.byref(nu))
    if st:
        return None
    return out[: nu.value].copy()


def plan_pair(X, N=N_DEFAULT, hmax=0.5, tol=1e-19):
    """Meshes for both halves; the tail tolerance is relaxed (1e-19 -> 1e-15) if no step passes."""
    X = np.asarray(X, float)
    out = []
    for z in (X[0:4], [X[4], X[5], X[6], X[7] * X[3]]):
        s = None
        for t in (tol, 1e-17, 1e-15):
            s = plan(z, N, hmax, t)
            if s is not None:
                break
        out.append(s)
    return out[0], out[1]


def glue(Xlo, Xhi, Klo, Khi, sl, sr, flags=0, N=N_DEFAULT):
    """Interval enclosure of F (7) and its Jacobian (7x8) over the box [Xlo, Xhi] x [Klo, Khi]."""
    L = lib()
    Xlo, Xhi, sl, sr = arr(Xlo), arr(Xhi), arr(sl), arr(sr)
    Flo, Fhi, Dlo, Dhi = np.zeros(7), np.zeros(7), np.zeros(56), np.zeros(56)
    zl, zr = ctypes.c_int(0), ctypes.c_int(0)
    st = L.glue_eval(P(Xlo), P(Xhi), float(Klo), float(Khi), N, len(sl), P(sl), len(sr), P(sr), flags,
                     P(Flo), P(Fhi), P(Dlo), P(Dhi), ctypes.byref(zl), ctypes.byref(zr))
    return st, Flo, Fhi, Dlo.reshape(7, 8), Dhi.reshape(7, 8), (zl.value, zr.value)


def kval(Xlo, Xhi):
    L = lib()
    a, b = np.zeros(6), np.zeros(6)
    L.kvalue(P(arr(Xlo)), P(arr(Xhi)), P(a), P(b))
    return a, b


def krawczyk(j, xc, S, Kc, Kint, C, Flo, Fhi, Dlo, Dhi, Ylo, Yhi):
    L = lib()
    klo, khi, q = np.zeros(7), np.zeros(7), np.zeros(1)
    inside = L.krawczyk(int(j), P(arr(xc)), float(S[0]), float(S[1]), float(Kc), float(Kint[0]),
                        float(Kint[1]), P(np.zeros(8)), P(arr(C)), P(arr(Flo)), P(arr(Fhi)), P(arr(Dlo)),
                        P(arr(Dhi)), P(arr(Ylo)), P(arr(Yhi)), P(klo), P(khi), P(q))
    return inside, klo, khi, q[0]


def others(j):
    return [k for k in range(8) if k != j]


def certify_box(j, xc, S, Kc, Kint, rad, C, sl, sr, flags=1, junctions=(), iters=4):
    """Parametric Krawczyk on one box.

    j: fixed coordinate; xc: centre (8, a numerical solution at (sc, Kc)); S: interval of X_j;
    Kint: interval of K; rad: radii (7) of Y around xc (others(j) order); C: 7x7 preconditioner.
    sl, sr: meshes.  junctions: values of X_j at which a tight enclosure of the (unique) solution is
    wanted, for every K in Kint.  Returns a dict; 'ok' is True only if every interval test passed.
    """
    idx = others(j)
    xc = np.array(xc, float)
    xc[j] = 0.5 * (S[0] + S[1])
    Ylo = xc[idx] - rad
    Yhi = xc[idx] + rad
    # residual at the centre (point box)
    st0, F0lo, F0hi, _, _, _ = glue(xc, xc, Kc, Kc, sl, sr, 0)
    if st0:
        return dict(ok=False, why=f"centre shot {st0}")
    Xlo = xc.copy()
    Xhi = xc.copy()
    Xlo[idx], Xhi[idx] = Ylo, Yhi
    Xlo[j], Xhi[j] = S
    st1, _, _, Dlo, Dhi, _ = glue(Xlo, Xhi, Kint[0], Kint[1], sl, sr, flags)
    if st1:
        return dict(ok=False, why=f"box shot {st1}")
    ins, klo, khi, q = krawczyk(j, xc, S, Kc, Kint, C, F0lo, F0hi, Dlo, Dhi, Ylo, Yhi)
    res = dict(ok=bool(ins), q=q, klo=klo, khi=khi, Ylo=Ylo, Yhi=Yhi, Xlo=Xlo, Xhi=Xhi, why="" if ins else "not inside")
    if not ins:
        return res
    # physical checks on the whole box: g, a, P0, K positive (P0 from kvalue on the left data)
    a, b = kval(Xlo[:4], Xhi[:4])
    zR_lo = np.array([Xlo[4], Xlo[5], Xlo[6]])
    if not (Xlo[0] > 0 and Xlo[2] > 0 and Xlo[4] > 0 and Xlo[6] > 0 and a[5] > 0 and a[0] > 0):
        res.update(ok=False, why="positivity of g, a, P0, K")
        return res
    J = []
    for s in junctions:
        lo, hi = Ylo.copy(), Yhi.copy()
        for _ in range(iters):
            insj, jlo, jhi, _ = krawczyk(j, xc, (s, s), Kc, Kint, C, F0lo, F0hi, Dlo, Dhi, lo, hi)
            lo, hi = np.maximum(lo, jlo), np.minimum(hi, jhi)
        e_lo = np.empty(8)
        e_hi = np.empty(8)
        e_lo[idx], e_hi[idx] = lo, hi
        e_lo[j] = e_hi[j] = s
        J.append((e_lo, e_hi))
    res["junctions"] = J
    return res


# ---------------------------------------------------------------------------------------------
# Multiple shooting (the version used for the certificates).  The full vector is
#   V = (X (8), left nodes, right nodes), nodes = states (G,G',Q,Q',w,Y) at the ends of the steps
# except the last one of each half.  See up_shoot.cpp ms_eval for the equations.

def ms_nodes(z, steps, N=N_DEFAULT):
    L = lib()
    out = np.zeros(6 * len(steps))
    st = L.ms_nodes(P(arr(z)), N, len(steps), P(arr(steps)), P(out))
    return st, out.reshape(-1, 6)


def ms_centre(X, sl, sr, N=N_DEFAULT):
    X = np.asarray(X, float)
    s1, nl = ms_nodes(X[0:4], sl, N)
    s2, nr = ms_nodes([X[4], X[5], X[6], X[7] * X[3]], sr, N)
    if s1 or s2:
        return None
    return np.concatenate([X, nl[:-1].ravel(), nr[:-1].ravel()])


def ms_eval(Vlo, Vhi, Klo, Khi, sl, sr, flags=0, N=N_DEFAULT):
    L = lib()
    M = len(Vlo)
    Flo, Fhi = np.zeros(M - 1), np.zeros(M - 1)
    Dlo, Dhi = np.zeros((M - 1) * M), np.zeros((M - 1) * M)
    zl, zr = ctypes.c_int(0), ctypes.c_int(0)
    st = L.ms_eval(M, P(arr(Vlo)), P(arr(Vhi)), float(Klo), float(Khi), N, len(sl), P(arr(sl)), len(sr),
                   P(arr(sr)), flags, P(Flo), P(Fhi), P(Dlo), P(Dhi), ctypes.byref(zl), ctypes.byref(zr))
    return st, Flo, Fhi, Dlo.reshape(M - 1, M), Dhi.reshape(M - 1, M), (zl.value, zr.value)


def ms_krawczyk(j, Vc, Flo, Fhi, Dlo, Dhi, S, Kc, Kint, C, Ylo, Yhi, junctions=(), iters=5):
    L = lib()
    M = len(Vc)
    n = M - 1
    klo, khi, q = np.zeros(n), np.zeros(n), np.zeros(1)
    nj = len(junctions)
    sj = arr(list(junctions) + [0.0])
    jlo, jhi = np.zeros(max(1, nj) * n), np.zeros(max(1, nj) * n)
    ins = L.ms_krawczyk(M, int(j), P(arr(Vc)), P(arr(Flo)), P(arr(Fhi)), P(arr(Dlo.ravel())), P(arr(Dhi.ravel())),
                        float(S[0]), float(S[1]), float(Kc), float(Kint[0]), float(Kint[1]), P(arr(C.ravel())),
                        P(arr(Ylo)), P(arr(Yhi)), P(klo), P(khi), P(q), nj, P(sj), iters, P(jlo), P(jhi))
    return ins, klo, khi, q[0], jlo.reshape(-1, n)[:nj], jhi.reshape(-1, n)[:nj]


def certify_ms(j, X, S, Kc, Kint, sl, sr, fac=2.0, rel=2e-9, absr=1e-12, flags=1, junctions=(),
               N=N_DEFAULT, Yrad=None):
    """Parametric Krawczyk for the multiple-shooting system on one box.

    X: numerical solution (8) at X[j] = mid(S) and K = Kc.  The unknown box is centred at the
    multiple-shooting vector of X; its radii are fac * (first-order variation over S x Kint) + margin,
    unless Yrad (n radii) is given.  Returns a dict with 'ok' and the enclosures of the X part over the
    whole box ('Xlo','Xhi') and at the junction parameters ('J' list of (lo, hi) in R^8).
    """
    X = np.array(X, float)
    sc = 0.5 * (S[0] + S[1])
    X[j] = sc
    Vc = ms_centre(X, sl, sr, N)
    if Vc is None:
        return dict(ok=False, why="centre nodes")
    M = len(Vc)
    idx = [k for k in range(M) if k != j]
    st, F0lo, F0hi, D0lo, D0hi, _ = ms_eval(Vc, Vc, Kc, Kc, sl, sr, 0, N)
    if st:
        return dict(ok=False, why=f"centre eval {st}")
    Dm = 0.5 * (D0lo + D0hi)
    Dy = Dm[:, idx]
    try:
        C = np.linalg.inv(Dy)
    except np.linalg.LinAlgError:
        return dict(ok=False, why="singular")
    if Yrad is None:
        ds = -C @ Dm[:, j]
        dK = C[:, -1]  # d y / d K : F_K = -e_n  ->  dy/dK = C e_n
        rad = fac * (np.abs(ds) * 0.5 * (S[1] - S[0]) + np.abs(dK) * 0.5 * (Kint[1] - Kint[0]))
        # residual of the numerical centre, propagated by the preconditioner (untrusted estimate)
        resid = np.abs(C) @ np.maximum(np.abs(F0lo), np.abs(F0hi))
        rad += 4 * resid + rel * np.abs(Vc[idx]) + absr
    else:
        rad = np.asarray(Yrad, float)
    Ylo, Yhi = Vc[idx] - rad, Vc[idx] + rad
    Vlo, Vhi = Vc.copy(), Vc.copy()
    Vlo[idx], Vhi[idx] = Ylo, Yhi
    Vlo[j], Vhi[j] = S
    st, Flo, Fhi, Dlo, Dhi, _ = ms_eval(Vlo, Vhi, Kint[0], Kint[1], sl, sr, flags, N)
    if st:
        return dict(ok=False, why=f"box eval {st}", rad=rad)
    ins, klo, khi, q, jlo, jhi = ms_krawczyk(j, Vc, F0lo, F0hi, Dlo, Dhi, S, Kc, Kint, C, Ylo, Yhi, junctions)
    res = dict(ok=bool(ins), q=q, why="" if ins else "not inside", rad=rad, M=M,
               Xlo=Vlo[:8].copy(), Xhi=Vhi[:8].copy())
    if not ins:
        res["excess"] = float(np.max(np.maximum(klo - Ylo, Yhi - khi) * 0 + np.maximum((khi - klo) / (Yhi - Ylo), 0)))
        return res
    # physical sign checks over the box (CERTIFIED by outward rounding): g, a > 0, P0 > 0, K > 0
    a, b = kval(Vlo[:4], Vhi[:4])
    if not (Vlo[0] > 0 and Vlo[2] > 0 and Vlo[4] > 0 and Vlo[6] > 0 and a[5] > 0 and a[0] > 0):
        res.update(ok=False, why="positivity of g, a, P0, K")
        return res
    # enclosure of the X part: Krawczyk image (unknowns) and S (parameter)
    ex_lo, ex_hi = Vlo[:8].copy(), Vhi[:8].copy()
    for t, k in enumerate(idx):
        if k < 8:
            ex_lo[k], ex_hi[k] = klo[t], khi[t]
    res["Elo"], res["Ehi"] = ex_lo, ex_hi
    J = []
    for i, s in enumerate(junctions):
        lo, hi = np.empty(8), np.empty(8)
        for t, k in enumerate(idx):
            if k < 8:
                lo[k], hi[k] = jlo[i][t], jhi[i][t]
        lo[j] = hi[j] = s
        J.append((lo, hi))
    res["J"] = J
    return res


def certify_chart(jf, X, box, sl, sr, fac=2.0, rel=1e-12, absr=1e-14, flags=1, N=N_DEFAULT, K=None):
    """Two-parameter chart: V[jf[0]], V[jf[1]] range over box = ((lo0, hi0), (lo1, hi1)); the other
    unknowns solve the node and glue equations (K row omitted).  X: numerical solution at the box centre.
    Returns dict with ok, the enclosure of X over the whole box (Elo, Ehi) and of K (Klo, Khi)."""
    L = lib()
    X = np.array(X, float)
    pc = np.array([0.5 * (box[0][0] + box[0][1]), 0.5 * (box[1][0] + box[1][1])])
    X[jf[0]], X[jf[1]] = pc
    Vc = ms_centre(X, sl, sr, N)
    if Vc is None:
        return dict(ok=False, why="centre nodes")
    M = len(Vc)
    idx = [k for k in range(M) if k not in jf]
    Kc = 0.0
    st, F0lo, F0hi, D0lo, D0hi, _ = ms_eval(Vc, Vc, Kc, Kc, sl, sr, 4, N)
    if st:
        return dict(ok=False, why=f"centre eval {st}")
    n = M - 2
    F0lo, F0hi, D0lo, D0hi = F0lo[:n], F0hi[:n], D0lo[:n], D0hi[:n]
    Dm = 0.5 * (D0lo + D0hi)
    try:
        C = np.linalg.inv(Dm[:, idx])
    except np.linalg.LinAlgError:
        return dict(ok=False, why="singular")
    hw = np.array([0.5 * (box[0][1] - box[0][0]), 0.5 * (box[1][1] - box[1][0])])
    dp0 = -C @ Dm[:, jf[0]]
    dp1 = -C @ Dm[:, jf[1]]
    resid = np.abs(C) @ np.maximum(np.abs(F0lo), np.abs(F0hi))
    rad = fac * (np.abs(dp0) * hw[0] + np.abs(dp1) * hw[1]) + 4 * resid + rel * np.abs(Vc[idx]) + absr
    Ylo, Yhi = Vc[idx] - rad, Vc[idx] + rad
    Vlo, Vhi = Vc.copy(), Vc.copy()
    Vlo[idx], Vhi[idx] = Ylo, Yhi
    Vlo[jf[0]], Vhi[jf[0]] = box[0]
    Vlo[jf[1]], Vhi[jf[1]] = box[1]
    st, Flo, Fhi, Dlo, Dhi, _ = ms_eval(Vlo, Vhi, 0.0, 0.0, sl, sr, flags | 4, N)
    if st:
        return dict(ok=False, why=f"box eval {st}")
    klo, khi, q = np.zeros(n), np.zeros(n), np.zeros(1)
    jfa = np.array(jf, dtype=np.int32)
    ins = L.ms_krawczyk2(M, jfa.ctypes.data_as(ctypes.POINTER(ctypes.c_int)), P(Vc), P(F0lo), P(F0hi),
                         P(arr(Dlo[:n].ravel())), P(arr(Dhi[:n].ravel())), P(arr([box[0][0], box[1][0]])),
                         P(arr([box[0][1], box[1][1]])), P(arr(C.ravel())), P(Ylo), P(Yhi), P(klo), P(khi), P(q))
    res = dict(ok=bool(ins), q=q[0], why="" if ins else "not inside", M=M, Vlo=Vlo, Vhi=Vhi)
    if not ins:
        return res
    Elo, Ehi = Vlo[:8].copy(), Vhi[:8].copy()
    for t, k in enumerate(idx):
        if k < 8:
            Elo[k], Ehi[k] = klo[t], khi[t]
    a, b = kval(Elo[:4], Ehi[:4])
    if not (Elo[0] > 0 and Elo[2] > 0 and Elo[4] > 0 and Elo[6] > 0 and a[5] > 0 and a[0] > 0):
        res.update(ok=False, why="positivity of g, a, P0, K")
        return res
    res.update(Elo=Elo, Ehi=Ehi, Klo=a[0], Khi=b[0], Kgrad=(a[1:5], b[1:5]))
    return res
