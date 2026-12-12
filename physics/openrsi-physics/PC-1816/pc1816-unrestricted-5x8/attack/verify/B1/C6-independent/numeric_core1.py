"""Adversarial numerical search for a realization of P4 core 1 (independent of real3.py).

Physical form: G = diag(1, e^{t1}, e^{t2}), |t_i| <= T (t_i = T tanh p_i); Alice settings are
unitaries U_x = Cayley(H_x) (H_x Hermitian, 9 real parameters each).  Edge (u,v) requires
phi_u^* G phi_v = 0.  Residual per edge: the cosine between the steered vectors,
   c_uv = phi_u^* G phi_v / sqrt(phi_u^* G phi_u * phi_v^* G phi_v)   (scale invariant),
objective F = sum |c_uv|^2.  Solver: scipy least_squares (TRF, 2-point Jacobian), random starts.
For the best point at each T we also evaluate the certificate's quantities at the actual
B = U_3^T G^{-1} conj(U_3) (matrix of K in setting-3 K-orthonormal coordinates), normalised by
lambda_max(B)^4:  RHS (strictly positive for PD B) and d1*det(B).
"""
import json
import sys
import time
import numpy as np
from multiprocessing import get_context
from scipy.optimize import least_squares

STATE = ("/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/"
         "nonmax/results/cegar_P4B11_state.json")
EDGES = [tuple(map(tuple, e)) for e in json.load(open(STATE))["cores"][1]]
P = 4


def cayley(h):
    H = np.zeros((3, 3), complex)
    H[0, 0], H[1, 1], H[2, 2] = h[0], h[1], h[2]
    H[0, 1] = h[3] + 1j * h[4]
    H[0, 2] = h[5] + 1j * h[6]
    H[1, 2] = h[7] + 1j * h[8]
    H[1, 0], H[2, 0], H[2, 1] = np.conj(H[0, 1]), np.conj(H[0, 2]), np.conj(H[1, 2])
    Id = np.eye(3)
    return np.linalg.solve(Id - 1j * H, Id + 1j * H)


def unpack(x, T):
    t = np.array([0.0, T * np.tanh(x[0]), T * np.tanh(x[1])])
    g = np.exp(t)
    Us = [cayley(x[2 + 9 * k: 11 + 9 * k]) for k in range(P)]
    return g, Us, t


def resid(x, T):
    g, Us, _ = unpack(x, T)
    out = []
    for (xa, a), (yb, b) in EDGES:
        pu, pv = Us[xa][:, a], Us[yb][:, b]
        num = np.conj(pu) @ (g * pv)
        den = np.sqrt((np.conj(pu) @ (g * pu)).real * (np.conj(pv) @ (g * pv)).real)
        c = num / den
        out += [c.real, c.imag]
    return np.array(out)


def cert_quantities(g, U3):
    B = U3.T @ np.diag(1.0 / g) @ np.conj(U3)
    lam = np.linalg.eigvalsh(B)
    s = lam.max()
    Bn = B / s
    d0, d1, d2 = Bn[0, 0].real, Bn[1, 1].real, Bn[2, 2].real
    n01, n02 = abs(Bn[0, 1]) ** 2, abs(Bn[0, 2]) ** 2
    det = np.linalg.det(Bn).real
    m01 = d0 * d1 - n01
    rhs = d1 * det + m01 * n02 + d1 * d2 * (n01 + n02) + d0 * d2 * n01
    r0 = (Bn @ Bn)[0, 2]
    return dict(kappa=float(lam.max() / lam.min()), rhs_norm=float(rhs), d1det_norm=float(d1 * det),
                abs_r0_norm=float(abs(r0)))


def one(args):
    T, seed = args
    rng = np.random.default_rng(seed)
    x0 = np.concatenate([rng.normal(size=2) * 0.7, rng.normal(size=9 * P) * 0.8])
    try:
        sol = least_squares(resid, x0, args=(T,), method="trf", xtol=1e-15, ftol=1e-15, gtol=1e-15,
                            max_nfev=4000)
    except Exception as ex:  # pragma: no cover
        return dict(T=T, seed=seed, F=np.inf, err=str(ex))
    F = float(np.sum(sol.fun ** 2))
    g, Us, t = unpack(sol.x, T)
    d = dict(T=T, seed=seed, F=F, tanh=[float(np.tanh(sol.x[0])), float(np.tanh(sol.x[1]))],
             logratio=float(t.max() - t.min()))
    d.update(cert_quantities(g, Us[3]))
    return d


if __name__ == "__main__":
    Ts = [float(a) for a in sys.argv[1].split(",")] if len(sys.argv) > 1 else [1, 2, 3, 4, 6, 9]
    nstart = int(sys.argv[2]) if len(sys.argv) > 2 else 48
    out_path = sys.argv[3] if len(sys.argv) > 3 else "numeric_core1.json"
    results = {}
    t0 = time.time()
    with get_context("spawn").Pool(2) as pool:
        for T in Ts:
            runs = pool.map(one, [(T, 1000 * int(T * 10) + s) for s in range(nstart)])
            runs.sort(key=lambda r: r["F"])
            best = runs[0]
            results[str(T)] = dict(best=best, top5=[r["F"] for r in runs[:5]],
                                   n=len(runs), wall=time.time() - t0)
            print(f"T={T:4.1f}  best F={best['F']:.3e}  kappa(G)={best['kappa']:.3e} "
                  f"(log ratio {best['logratio']:.2f}, bound 2T={2*T:.1f}) tanh={best['tanh']}  "
                  f"RHS/lmax^4={best['rhs_norm']:.3e}  d1 det/lmax^4={best['d1det_norm']:.3e}  "
                  f"|r0|/lmax^2={best['abs_r0_norm']:.3e}  top5={['%.1e' % f for f in results[str(T)]['top5']]}  "
                  f"[{time.time()-t0:.0f}s]", flush=True)
            json.dump(results, open(out_path, "w"), indent=1)
    print("done", flush=True)
