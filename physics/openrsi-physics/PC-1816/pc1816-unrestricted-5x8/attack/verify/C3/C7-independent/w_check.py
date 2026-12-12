"""Per-word excludability at a marginal G (own code): word w is excludable at G iff
G in cone{l l^dag : special lines l with S(l) meeting R(w)} + sum_{a in R(w)} PSD(a^perp).
(Bob vectors b' = conj(C) b must be orthogonal to Alice rays; POVM condition becomes sum c b' b'^dag = rho_A^T.)
Checks all 2187 words via orbit representatives of the 72-element symmetry group when G is invariant,
otherwise all words.  Numerical (Clarabel), with an independent feasibility re-check of the returned solution."""
import sys, json, time
import numpy as np
import cvxpy as cp
import zw
from zw import *

check_config()
lines, S = special_lines()
NL = len(lines)
vl = [tonp(v) / np.linalg.norm(tonp(v)) for v in lines]
ra = [tonp(a) / np.linalg.norm(tonp(a)) for a in RAYS]
Bpl = []
for a in ra:
    M = np.eye(3, dtype=complex) - np.outer(a, a.conj())
    U, s, Vh = np.linalg.svd(M)
    Bpl.append(U[:, :2])
rid = {RAYLAB[r]: r for r in range(NRAY)}

def word_rays(w):
    return [rid[(x, int(w[x]))] for x in range(NSET)]

def excludable(w, G):
    R = set(word_rays(w))
    L = [l for l in range(NL) if S[l] & R]
    c = cp.Variable(len(L), nonneg=True)
    Ms = [cp.Variable((2, 2), hermitian=True) for _ in R]
    Rl = sorted(R)
    expr = sum(c[k] * np.outer(vl[l], vl[l].conj()) for k, l in enumerate(L))
    for M, a in zip(Ms, Rl):
        expr = expr + Bpl[a] @ M @ Bpl[a].conj().T
    # maximise a slack t: G - t I ... use feasibility with min-eig margin on plane blocks
    cons = [expr == G] + [M >> 0 for M in Ms]
    prob = cp.Problem(cp.Minimize(0), cons)
    prob.solve(solver=cp.CLARABEL)
    if prob.status not in ('optimal', 'optimal_inaccurate'):
        return False, prob.status, None
    # independent residual check
    tot = sum(c.value[k] * np.outer(vl[l], vl[l].conj()) for k, l in enumerate(L))
    mineig = 0.0
    for M, a in zip(Ms, Rl):
        Mv = (M.value + M.value.conj().T) / 2
        mineig = min(mineig, np.linalg.eigvalsh(Mv)[0])
        tot = tot + Bpl[a] @ Mv @ Bpl[a].conj().T
    resid = np.abs(tot - G).max()
    return True, prob.status, (resid, mineig, float(c.value.min()) if len(L) else 0.0)

if __name__ == '__main__':
    cands = {
        'I/3': np.eye(3) / 3,
        'diag(.3,.3,.4)': np.diag([0.3, 0.3, 0.4]),
        'diag(3,4,4)/11': np.diag([3, 4, 4]) / 11,
        'diag(4,3,4)/11': np.diag([4, 3, 4]) / 11,
        'diag(4,4,3)/11': np.diag([4, 4, 3]) / 11,
    }
    for nvec_name, n in [('n=(0,1,i)', np.array([0, 1, 1j]) / np.sqrt(2)), ('n=(0,1,-i)', np.array([0, 1, -1j]) / np.sqrt(2)),
                         ('n=(0,1,1)', np.array([0, 1, 1]) / np.sqrt(2)), ('n=(0,1,-1)', np.array([0, 1, -1]) / np.sqrt(2)),
                         ('n=(1,1,0)', np.array([1, 1, 0]) / np.sqrt(2)), ('n=(1,-1,0)', np.array([1, -1, 0]) / np.sqrt(2)),
                         ('n=(1,i,0)', np.array([1, 1j, 0]) / np.sqrt(2)), ('n=(1,-i,0)', np.array([1, -1j, 0]) / np.sqrt(2))]:
        cands['(4I - n n^dag)/11, ' + nvec_name] = (4 * np.eye(3) - np.outer(n, n.conj())) / 11
    which = sys.argv[1:] if len(sys.argv) > 1 else list(cands)
    out = {}
    for name in which:
        G = cands[name]
        t0 = time.time()
        bad = []; worst = [0, 0, 0]
        for wi in range(NW):
            ok, st, info = excludable(WORDS[wi], G)
            if not ok:
                bad.append((wi, st))
                if len(bad) >= 3:
                    break
            else:
                worst = [max(worst[0], info[0]), min(worst[1], info[1]), min(worst[2], info[2])]
        res = {'eig': np.linalg.eigvalsh(G).tolist(), 'all_excludable': len(bad) == 0,
               'first_unexcludable': [(WORDS[b[0]].tolist(), b[1]) for b in bad],
               'max_resid': worst[0], 'min_plane_eig': worst[1], 'min_c': worst[2], 'secs': time.time() - t0}
        print(name, res, flush=True)
        out[name] = res
        json.dump(out, open('w_check_%s.json' % ('all' if len(which) > 1 else 'one'), 'w'), indent=1, default=str)
