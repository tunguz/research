"""Floating-point estimate of the near-peak (concave quadratic) chart of PHASE_COORDINATES.md.

PHASE_COORDINATES.md proves, for sufficiently large n, that the order-n fiber is one circle on the
window k = log(K/K_n) >= -c_* l^-4, with c_* > 0 absolute but not explicit.  On that window k is a
concave function on the analytic chart (t, z) (tilt and fast amplitude), with Hessian at the seed
tending to diag(-25/8, -320/pi^2) in the variables scaled by b.

This script measures, on the fibers of Experiment 2 (orders 4-12, floating point), how far above the
peak the concave quadratic description holds, using the chart (rho/b, h): rho = log(aR/aL) is the
log slope ratio (a tilt coordinate) and h = <eta v> is the fast amplitude of BOUNDED_DEFICIT.md
(already scaled by b).  With dtau = tau - tau_peak (tau = b^-2 log(K_*/K)), the quadratic model gives
    rho_K / b = A_rho sqrt(dtau),        h_sym = A_h sqrt(dtau),
for the half-axes (rho_K at the Kerr vertices h = 0, h_sym at the reflection-symmetric points rho = 0).
The limit Hessian predicts A_h = pi / sqrt(160) = 0.24837 exactly (fast-amplitude direction).

Reported per order (all FLOATING POINT):
  A_rho, A_h (fitted at the two levels nearest the peak);
  dev(dtau): relative deviation of each half-axis from the quadratic law;
  dtau_q(tol): the largest tabulated dtau up to which both deviations stay below tol;
  convexity of every fiber in the (rho/b, h) plane (tested with a minimum spacing, see convex());
  convexity of tau along both axes (second differences of tau against the half-axes);
  c_*(tol) = b^2 l^4 dtau_q(tol)   (since -k l^4 = b^2 l^4 (tau - tau_n) and tau_peak ~ tau_n);
  delta3(tol) = tau_peak + dtau_q(tol) - 15/4, the covered window above 15/4.

Usage:  EXP2_DATA=DIR python3 -B up_cstar.py > up_cstar.txt
"""
import math
import os
import pathlib

import numpy as np

KSTAR = 32 / 729


def convex(x, y, frac=0.02):
    """Sign changes of the turning direction along the closed polyline (x, y), after resampling at a
    minimum spacing of frac times the diameter (removes the duplicate points of the trace)."""
    P = np.c_[x, y]
    diam = max(np.ptp(x), np.ptp(y))
    keep = [0]
    for i in range(1, len(P)):
        if np.hypot(*(P[i] - P[keep[-1]])) > frac * diam:
            keep.append(i)
    Q = P[keep]
    Q = np.vstack([Q, Q[:2]])
    d = np.diff(Q, axis=0)
    cr = d[:-1, 0] * d[1:, 1] - d[:-1, 1] * d[1:, 0]
    s = np.sign(cr[np.abs(cr) > 1e-12 * np.abs(cr).max()])
    return int((s != s[0]).sum())


def analyse(n, data):
    d = np.load(data / f"exp2_fibers_n{n:02d}.npz")
    l = n + 3
    b = 10 / (3 * l * (l + 1) - 8)
    tpk = math.log(KSTAR / float(d["peak"])) / b**2
    rows = []
    for key in sorted([k for k in d.files if k.startswith("obs_")], key=lambda k: float(k[4:])):
        o = d[key]
        tau = float(key[4:])
        rho, h, eL = o[:, 4] / b, o[:, 9], o[:, 10]
        rK = np.abs(rho[eL == 0]).mean()
        hs = []
        for i in range(len(rho) - 1):
            if rho[i] * rho[i + 1] < 0:
                t = rho[i] / (rho[i] - rho[i + 1])
                hs.append(abs(h[i] + t * (h[i + 1] - h[i])))
        rows.append((tau, tau - tpk, rK, np.mean(hs), convex(rho, h)))
    R = np.array([r[:4] for r in rows])
    dt = R[:, 1]
    y2r, y2h = R[:, 2] ** 2 / dt, R[:, 3] ** 2 / dt
    Ar2 = y2r[0] - (y2r[1] - y2r[0]) / (dt[1] - dt[0]) * dt[0]
    Ah2 = y2h[0] - (y2h[1] - y2h[0]) / (dt[1] - dt[0]) * dt[0]
    devr, devh = np.sqrt(y2r / Ar2) - 1, np.sqrt(y2h / Ah2) - 1

    def axis_convex(xs):
        x = np.r_[0, xs]
        t = np.r_[0, dt]
        s = np.diff(t) / np.diff(x)
        return bool((np.diff(s) > 0).all())

    return dict(n=n, b=b, l=l, tpk=tpk, Ar=math.sqrt(Ar2), Ah=math.sqrt(Ah2), rows=rows, devr=devr, devh=devh,
                axr=axis_convex(R[:, 2]), axh=axis_convex(R[:, 3]))


def main():
    data = pathlib.Path(os.environ["EXP2_DATA"])
    print("Near-peak chart, FLOATING POINT, from the Experiment 2 fibers (chart rho/b, h)")
    print("pi/sqrt(160) =", f"{math.pi / math.sqrt(160):.5f}", "(predicted A_h)")
    print()
    print("n  b        tau_peak  15/4-tau_peak  A_rho*b  A_h     fibers_nonconvex  tau_convex_along_axes")
    res = [analyse(n, data) for n in range(4, 13)]
    for r in res:
        nb = sum(1 for x in r["rows"] if x[4])
        print(f"{r['n']:<2} {r['b']:.5f}  {r['tpk']:.4f}    {3.75 - r['tpk']:.4f}         {r['Ar'] * r['b']:.4f}   "
              f"{r['Ah']:.4f}  {nb:>2} of {len(r['rows'])}          {r['axr'] and r['axh']}")
    print()
    print("Deviation from the quadratic law, max(|dev_rho|, |dev_h|), by dtau = tau - tau_peak:")
    for r in res:
        s = " ".join(f"{x[1]:.2f}:{max(abs(a), abs(c)):.3f}" for x, a, c in zip(r["rows"], r["devr"], r["devh"]))
        print(f"n={r['n']}: {s}")
    print()
    print("Window where the quadratic law holds to tol (largest tabulated dtau), c_* = b^2 l^4 dtau,")
    print("delta3 = tau_peak + dtau - 15/4:")
    print("n   tol    dtau_q    c_*      delta3")
    for r in res:
        dev = np.maximum(np.abs(r["devr"]), np.abs(r["devh"]))
        for tol in (0.01, 0.05, 0.10):
            good = [x[1] for x, e in zip(r["rows"], dev) if e <= tol]
            # largest dtau such that all smaller tabulated ones also pass
            dmax = 0.0
            for x, e in zip(r["rows"], dev):
                if e > tol:
                    break
                dmax = x[1]
            c = r["b"] ** 2 * r["l"] ** 4 * dmax
            print(f"{r['n']:<3} {tol:.2f}  {dmax:8.3f}  {c:8.2f}  {r['tpk'] + dmax - 3.75:8.3f}")


if __name__ == "__main__":
    main()
