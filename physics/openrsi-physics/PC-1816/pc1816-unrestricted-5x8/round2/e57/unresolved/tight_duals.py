import numpy as np, cvxpy as cp, warnings, json
warnings.filterwarnings('ignore')
import core, wset
eng = core.Engine()
C = eng.C
planes = {C.slot[s]: wset.plane_basis(a) for s, a in enumerate(C.rays)}
np.set_printoptions(precision=4, suppress=True, linewidth=150)
def Dw_extreme(w, Z):
    H = cp.Variable((3, 3), hermitian=True)
    cons = [cp.real(cp.trace(H)) == 0, cp.norm(H, 'fro') <= 1]
    for x in range(C.m):
        U = planes[(x, w[x])]
        cons.append(U.conj().T @ H @ U >> 0)
    p = cp.Problem(cp.Minimize(cp.real(cp.trace(Z @ H))), cons)
    try:
        p.solve(solver=cp.CLARABEL)
    except Exception:
        try:
            p.solve(solver=cp.SCS, eps=1e-9, max_iters=200000)
        except Exception:
            return None, None
    return p.value, H.value
rng = np.random.default_rng(0)
for w in [C.words[eng.orbits[0][0]], C.words[eng.orbits[4][0]]]:
    print('word', w)
    Hs = []
    for k in range(40):
        Z = rng.normal(size=(3,3)) + 1j*rng.normal(size=(3,3)); Z = Z + Z.conj().T
        val, H = Dw_extreme(w, Z)
        if H is not None and np.linalg.norm(H) > 1e-6:
            Hs.append(H)
    M = np.array([np.concatenate([H.real.flatten(), H.imag.flatten()]) for H in Hs])
    s = np.linalg.svd(M, compute_uv=False)
    print('  span dimension of D_w^0 (sv > 1e-6):', int((s > 1e-6 * s[0]).sum()), 'svals', np.round(s[:9], 5))
    for H in Hs[:3]:
        ev = np.linalg.eigvalsh(H)
        print('  H (scaled) =\n', H / np.max(np.abs(H)), '\n  eig', ev)
    # rays of the word
    print('  rays*sqrt3:', [np.round(C.rays[3*x + w[x]] * np.sqrt(3), 3) for x in range(6)])
