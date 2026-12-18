"""Checks of the eigenvalue formulation (README section 4.1). FLOATING POINT.

1. Census: at census solutions of orders 0-5 (left axis data), lambda_n = 0 to within the census accuracy, with
   lambda_{n-1} < 0 < lambda_{n+1}; I(0) = n + 1.
2. Independent discretisation: on sample shots the Robin eigenvalues from the Pruefer shooting (I(lambda) = n + 1)
   agree with those of a second-order finite-difference matrix for -Y'' - V Y = lambda Y on [s_a, s_cut]
   (Dirichlet at s_a = first grid point, where the regular solution is ~ s^{7/2}; Robin Y' = beta Y at the cut),
   eigenvalues sorted, so the n-th eigenvalue is the one with n interior zeros.
3. Monotonicity of I(lambda) on a lambda grid.

Run: HF_LIB=SCRATCH/libhfshoot.so python3 hf_checks.py CENSUS_PKL RAYDIR OUT_TXT
"""
import math
import os
import pickle
import sys

import numpy as np
from scipy.linalg import eigh_tridiagonal

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hf_lib as H      # noqa: E402
import rp_lib as L      # noqa: E402


def census(P, out):
    rng = np.random.default_rng(1)
    rows = []
    for n in range(6):
        idx = [i for i, p in enumerate(P) if p['n'] == n and p.get('ok', True)]
        for i in rng.choice(idx, size=min(60, len(idx)), replace=False):
            p = P[i]
            K = p['K']
            g, pp = p['L']['g'], p['L']['p']
            D = H.Dense((math.log(g), math.log(pp)), (0.0, 0.0), K)
            if not D.ok:
                rows.append((K, n, np.nan, np.nan, np.nan, np.nan, 0))
                continue
            lam = [H.eig(D, k) if k >= 0 else np.nan for k in (n - 1, n, n + 1)]
            rows.append((K, n, D.I0 - (n + 1), lam[0], lam[1], lam[2], 1))
    rows = np.array(rows)
    ok = rows[:, 6] == 1
    print('## 1. Census solutions (60 per order, random, seed 1)', file=out)
    print('order | shots ok | max |I(0) - (n+1)| | max |lambda_n| | max |lambda_n|/(lambda_{n+1} - lambda_n) | '
          'lambda_{n-1} < 0 < lambda_{n+1} | K range', file=out)
    for n in range(6):
        m = ok & (rows[:, 1] == n)
        r = rows[m]
        gap = r[:, 5] - r[:, 4]
        sgn = np.all(r[:, 5] > 0) and (n == 0 or np.all(r[:, 3] < 0))
        print('%d | %d/%d | %.1e | %.1e | %.1e | %s | %.0e-%.4f' % (
            n, m.sum(), (rows[:, 1] == n).sum(), np.max(np.abs(r[:, 2])), np.max(np.abs(r[:, 4])),
            np.max(np.abs(r[:, 4])/gap), sgn, r[:, 0].min(), r[:, 0].max()), file=out)
    return rows


def fd_check(K, ang, R, rr, out, N=None):
    fr = L.Frame(K)
    e = np.array([math.cos(ang), math.sin(ang)])
    dA = fr.dirA(e)
    base = (float(fr.Ac[0]), float(fr.Ac[1]))
    rho = rr*R
    ds = 0.0025
    D = H.Dense(base, (rho*dA[0], rho*dA[1]), K, ds=ds)
    if not D.ok:
        return None
    n0 = int(math.floor(D.I0))
    ns = list(range(0, n0 + 3))
    lam_sh = [H.eig(D, n) for n in ns]
    # monotonicity of I(lambda)
    grid = np.linspace(min(lam_sh) - 1, max(lam_sh) + 1, 400)
    Ivals = np.array([D.mode_I(x) for x in grid])
    mono = bool(np.all(np.diff(Ivals) > 0))
    # finite differences on [s_a, S]: nodes s_a = s_0 < ... < s_N = S (uniform), Dirichlet at s_0, Robin at S
    V = H.V_series(D.C)
    sa = D.s[0]
    S = D.S
    M = int(round((S - sa)/ds))
    hh = (S - sa)/M
    sn = sa + hh*np.arange(M + 1)
    # V at the nodes from the Taylor rows (nearest grid row, shifted)
    j = np.clip(np.round((sn - D.s[0])/ds).astype(int), 0, len(D.s) - 1)
    t = sn - D.s[j]
    Vn = sum(V[j, k]*t**k for k in range(V.shape[1]))
    # unknowns Y_1..Y_N (Y_0 = 0); at node N the ghost point Y_{N+1} = Y_{N-1} + 2 h beta Y_N
    diag = 2/hh**2 - Vn[1:]
    off = -np.ones(M - 1)/hh**2
    diag[-1] = 2/hh**2 - Vn[-1] - 2*D.beta/hh
    # symmetrize the last row: multiply equation N by 1/2 (row N reads (2 - 2h beta)Y_N - 2 Y_{N-1})/h^2)
    d2 = diag.copy()
    d2[-1] = 0.5*diag[-1]
    w = np.ones(M)
    w[-1] = 0.5
    # generalized problem A y = lam W y with W = diag(w): transform y = W^{-1/2} z
    sw = np.sqrt(w)
    dz = d2/w
    oz = off/(sw[:-1]*sw[1:])
    lam_fd = eigh_tridiagonal(dz, oz, select='i', select_range=(0, len(ns) - 1), eigvals_only=True)
    print('K=%g ray %.4f rho/R=%g I=%.4f S=%.3f h=%.4f: I(lambda) increasing on 400 points: %s' % (
        K, ang, rr, D.I0, S, hh, mono), file=out)
    for n, a, b in zip(ns, lam_sh, lam_fd):
        print('   n=%d  shooting %.8f   finite differences %.8f   diff %.1e' % (n, a, b, a - b), file=out)
    return np.array(lam_sh), lam_fd


def main():
    L._lib = H.lib()
    P = pickle.load(open(sys.argv[1], 'rb'))
    raydir = sys.argv[2]
    with open(sys.argv[3], 'w') as out:
        census(P, out)
        print('\n## 2-3. Finite-difference eigenvalues and monotonicity of I(lambda)', file=out)
        for K, fn in ((1e-4, '0.0001'), (0.02, '0.02'), (0.0425, '0.0425')):
            d = dict(np.load('%s/rays_K%s_c_f0.50.npz' % (raydir, fn)))
            for i in (10, 200):
                for rr in (0.3, 0.9, 0.999):
                    fd_check(K, float(d['ang'][i]), float(d['R'][i]), rr, out)
                    out.flush()


if __name__ == '__main__':
    main()
