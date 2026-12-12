#!/usr/bin/env python3
"""Build cert_W.json: tight single-word duals H_w (Tr H_w = 0, PSD on the six
planes of w) for the 18 words of the orbit of (0,0,0,0,0,0) (one of the two
tight word orbits; it suffices); exact recognition in Z[sqrt(-3)], exact check
with verify_e1, positive spanning with weights 1 or 2 (equal Frobenius norms).
Usage: make_cert_W.py [out.json]"""
import json, math, os, sys, itertools, warnings
warnings.filterwarnings('ignore')
import numpy as np, cvxpy as cp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core, wset
import verify_e1 as V
from make_cert_I import BASES

eng = core.Engine()
C = eng.C
planes = {C.slot[s]: wset.plane_basis(a) for s, a in enumerate(C.rays)}

def tight_dual(w):
    """The unique (up to scale) H with Tr H = 0, PSD on the 6 planes of w, |H|_F = 1, max Tr(H Z) for random Z."""
    rng = np.random.default_rng(7)
    Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)); Z = Z + Z.conj().T
    H = cp.Variable((3, 3), hermitian=True)
    cons = [cp.real(cp.trace(H)) == 0, cp.norm(H, 'fro') <= 1]
    for x in range(C.m):
        U = planes[(x, w[x])]
        cons.append(U.conj().T @ H @ U >> 0)
    best = None
    for sgn in (1, -1):
        p = cp.Problem(cp.Maximize(sgn * cp.real(cp.trace(Z @ H))), cons)
        try:
            p.solve(solver=cp.CLARABEL)
        except Exception:
            p.solve(solver=cp.SCS, eps=1e-10, max_iters=500000)
        Hv = H.value
        if Hv is not None and np.linalg.norm(Hv) > 0.5:
            best = (Hv + Hv.conj().T) / 2
            break
    return best

def recognise(Hf):
    """Find integer vector h (diag, x01,y01,x02,y02,x12,y12) proportional to Hf."""
    comps = np.array([Hf[0, 0].real, Hf[1, 1].real, Hf[2, 2].real,
                      Hf[0, 1].real, Hf[0, 1].imag / math.sqrt(3),
                      Hf[0, 2].real, Hf[0, 2].imag / math.sqrt(3),
                      Hf[1, 2].real, Hf[1, 2].imag / math.sqrt(3)])
    j = int(np.argmax(np.abs(comps)))
    for d in range(1, 400):
        lam = d / abs(comps[j])
        v = comps * lam
        if np.max(np.abs(v - np.round(v))) < 1e-4:
            return [int(round(t)) for t in v]
    return None

cfg = V.build(BASES)
rays = cfg['rays']
e = [((2, 0), V.ZERO, V.ZERO), (V.ZERO, (2, 0), V.ZERO), (V.ZERO, V.ZERO, (2, 0))]
def plane_B(a):
    cands = [V.vconj(V.cross(a, ek)) for ek in e]
    cands = [c for c in cands if V.is_nonzero_vec(c)]
    return next([c1, c2] for c1, c2 in itertools.combinations(cands, 2) if not V.parallel(c1, c2))

items = []
# Orbit 0 of the word orbits (the orbit of the word (0,0,0,0,0,0)) consists of
# the 18 'tight' words for which D_w^0 = {H : Tr H = 0, H PSD on its planes}
# is a single ray; their duals already positively span the traceless space.
for oi in (0,):
    for wi in eng.orbits[oi]:
        w = C.words[wi]
        Hf = tight_dual(w)
        h = recognise(Hf)
        assert h is not None, ('no recognition', w)
        H = V.hermitian(h)
        assert h[0] + h[1] + h[2] == 0
        okp = all(V.psd_on_plane(H, plane_B(rays[3 * x + w[x]])) for x in range(6))
        print(oi, w, h, 'exact PSD on planes:', okp, flush=True)
        assert okp
        items.append({'word': list(w), 'H': h})
# positive weights: equalise the Frobenius norms (all squared norms are 12 or 48)
for it in items:
    h = it['H']
    n2 = h[0] ** 2 + h[1] ** 2 + h[2] ** 2 + 2 * sum(h[3 + 2 * i] ** 2 + 3 * h[4 + 2 * i] ** 2 for i in range(3))
    assert n2 in (12, 48), n2
    it['c'] = '1' if n2 == 48 else '2'
tot = [sum(int(it['c']) * it['H'][k] for it in items) for k in range(9)]
print('sum c_w H_w =', tot, ' rank =', V.rank_rational([it['H'] for it in items]))
assert all(t == 0 for t in tot)
out = sys.argv[1] if len(sys.argv) > 1 else 'cert_W.json'
json.dump({'description': 'E57 six-basis orbit [10,11,12,14,16,19]: tight single-word duals (Part II of verify_e1.py). '
           'H = [h00,h11,h22,x01,y01,x02,y02,x12,y12], H_ij = x_ij + y_ij*sqrt(-3) (i<j). Words list outcome indices per basis.',
           'bases': BASES, 'basis_library_indices': [10, 11, 12, 14, 16, 19], 'tight': items}, open(out, 'w'), indent=1)
