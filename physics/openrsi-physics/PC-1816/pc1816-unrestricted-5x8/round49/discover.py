"""Optional numerical discovery. Accept only exact integer replays."""

from consistent import layout, verify
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import minimize


def propose(A, B, zeros, steps=2000):
    sizes, eq = layout(A, B, zeros)
    loc = np.cumsum([0] + [n * n for n in sizes])
    row = []
    col = []
    vals = []
    for h, terms in enumerate(eq):
        for k, i, j, v in terms:
            for u, w in [(i, j), (j, i)]:
                row.append(loc[k] + u * sizes[k] + w)
                col.append(h)
                vals.append(v)
    M = coo_matrix(
        (np.array(vals, dtype=float), (row, col)), shape=(loc[-1], len(eq))
    ).tocsr()
    scales = 1 / np.sqrt(np.maximum(1, M.power(2).sum(axis=0).A1))
    M = M.multiply(scales).tocsr()
    Mt = M.T
    bysize = {}
    for k, n in enumerate(sizes):
        bysize.setdefault(n, []).append(k)
    ids = [
        np.array([np.arange(loc[k], loc[k + 1]).reshape(n, n) for k in kk])
        for n, kk in bysize.items()
    ]
    eye = np.concatenate([np.eye(n).ravel() for n in sizes])

    def fg(x):
        Z = M @ x - eye
        for idx in ids:
            w, U = np.linalg.eigh(Z[idx])
            Z[idx] = np.einsum("bij,bkj->bik",U * np.minimum(w, 0)[:, None, :],U)
        return np.sum(Z*Z) * 0.5, Mt @ Z

    opt = minimize(
        fg,
        np.zeros(len(eq)),
        jac=True,
        method="L-BFGS-B",
        options={"ftol": 1e-14, "maxiter": steps, "gtol": 1e-8, "maxcor": 16},
    )
    if not np.isfinite(opt.fun) or opt.fun >= 0.5:
        return
    for den in (10, 1000, 1000000):
        y = [round(x) for x in opt.x * scales * den]
        try:
            verify(A, B, zeros, y)
        except ValueError:
            continue
        return y
