"""L3 adversarial check (numerical): does Renner et al. App. F's region extend to every orientation?

Renner et al. arXiv:2604.26605v1 App. F treat the state sum_i sqrt(lambda_i)|ii> with Alice's five bases
(Eq. 57) written in the Schmidt basis, i.e. G = diag(lambda) in Alice's computational basis (basis 1).
The project's W is a set of matrices G (any orientation).  The set R_m = {G : Tr G = 1, G >= m I} with
m = (22 - sqrt259)/18 is convex with extreme points G_v = m I + (1 - 3m) v v^dag (v a unit vector), and
W is convex, so R_m is inside W iff every G_v is in W.

For each G we test all 243 words:
  (1) JRS / Renner Thm 1 Frobenius criterion on the normalized Gram matrix K_ij/sqrt(K_ii K_jj),
      K_ij = a_i^dag G a_j (sufficient for excludability): ||.||_F^2 <= 25/2.
  (2) For words failing (1): the exact single-word SDP (numerical): maximize t such that
      G - t I = sum_x B_x X_x B_x^dag, X_x >= 0 (2x2), B_x an orthonormal basis of a_x^perp.
      t > 0 (margin) means the word is excludable at G with room to spare; t < 0 means G is outside
      the single-word cone (not excludable).
Steered convention a = conj(u), u = columns of U_x of Eq. (57).
Labels: numerical (floating point, Clarabel SDP).
"""
import os
for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import itertools
import json
import sys
import time

import numpy as np
import cvxpy as cp
from scipy.optimize import minimize

OUT = os.path.dirname(os.path.abspath(__file__))
w = np.exp(2j * np.pi / 3)
U2 = np.array([[1, 1, w**2], [w, 1, w], [w**2, 1, 1]]) / np.sqrt(3)
Us = [np.eye(3, dtype=complex), U2, np.diag([1, 1, -1]) @ U2, np.diag([1, -1, 1]) @ U2,
      np.diag([-1, 1, 1]) @ U2]
for U in Us:
    assert np.allclose(U.conj().T @ U, np.eye(3))
U_cols = [[U[:, a] for a in range(3)] for U in Us]
A = [[np.conj(u) for u in basis] for basis in U_cols]  # steered rays
WORDS = list(itertools.product(range(3), repeat=5))
RAYS = np.array([[A[x][wd[x]] for x in range(5)] for wd in WORDS])  # (243, 5, 3)

# Check Eq. (60) of Renner et al.: |<A_a|x|A_a'|x'>| = 1/3 (a = a'), 2/3 (a != a') for x != x' in {2..5}
eq60_ok = True
for x, xp in itertools.combinations(range(1, 5), 2):
    for a in range(3):
        for ap in range(3):
            val = abs(np.vdot(U_cols[x][a], U_cols[xp][ap]))
            tgt = 1 / 3 if a == ap else 2 / 3
            eq60_ok &= abs(val - tgt) < 1e-12

m = (22 - np.sqrt(259)) / 18


def frob2_all(G):
    """Squared Frobenius norm of the normalized 5x5 Gram matrix for every word."""
    K = np.einsum('wxi,ij,wyj->wxy', RAYS.conj(), G, RAYS)
    d = np.real(np.einsum('wxx->wx', K))
    N = K / np.sqrt(d[:, :, None] * d[:, None, :])
    return np.sum(np.abs(N) ** 2, axis=(1, 2))


def perp_basis(a):
    a = a / np.linalg.norm(a)
    # orthonormal basis of a^perp
    M = np.eye(3) - np.outer(a, a.conj())
    vals, vecs = np.linalg.eigh(M)
    return vecs[:, vals > 0.5]


PERP = [[perp_basis(A[x][k]) for k in range(3)] for x in range(5)]


def word_margin(G, wd):
    t = cp.Variable()
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in range(5)]
    expr = 0
    for x in range(5):
        B = PERP[x][wd[x]]
        expr = expr + B @ Xs[x] @ B.conj().T
    cons = [X >> 0 for X in Xs] + [expr == G - t * np.eye(3)]
    prob = cp.Problem(cp.Maximize(t), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        prob.solve(solver=cp.SCS, eps=1e-9, max_iters=200000)
    return float(t.value) if t.value is not None else float('nan'), prob.status


def G_of(v, mm=m):
    v = v / np.linalg.norm(v)
    return mm * np.eye(3) + (1 - 3 * mm) * np.outer(v, v.conj())


def v_from_params(p):
    # p: 4 real numbers -> unit vector in C^3 up to phase (first entry real >= 0 not enforced)
    v = np.array([np.cos(p[0]), np.sin(p[0]) * np.cos(p[1]) * np.exp(1j * p[2]),
                  np.sin(p[0]) * np.sin(p[1]) * np.exp(1j * p[3])])
    return v


def main():
    t0 = time.time()
    rng = np.random.default_rng(20261207)
    log = open(os.path.join(OUT, 'orientation_check.log'), 'w')

    def say(*s):
        msg = ' '.join(str(x) for x in s)
        print(msg)
        log.write(msg + '\n')
        log.flush()

    say('m =', repr(m), ' eq60_ok =', eq60_ok)
    res = {'m': m, 'eq60_ok': bool(eq60_ok)}
    # Sanity: diagonal G at Renner's extreme spectrum and permutations; Renner bound 25 - 44 m + 18 m^2
    renner_bound = 25 - 44 * m + 18 * m * m
    diag_max = max(float(np.max(frob2_all(np.diag(p)))) for p in set(itertools.permutations([1 - 2 * m, m, m])))
    say('diagonal extreme: max Frobenius^2 over words =', diag_max, ' Renner bound (Eq.64 at lmax=1-2m) =', renner_bound)
    res['diag_extreme_max_frob2'] = diag_max
    res['renner_bound_at_m'] = renner_bound
    f_I = float(np.max(frob2_all(np.eye(3) / 3)))
    say('G = I/3: max Frobenius^2 =', f_I)
    res['I3_max_frob2'] = f_I

    # Structured directions: Alice rays, Bob-type rays, coordinate vectors, random
    structured = []
    for x in range(5):
        for k in range(3):
            structured.append(('alice_ray_%d_%d' % (x, k), A[x][k]))
            structured.append(('alice_u_%d_%d' % (x, k), U_cols[x][k]))
    for (x, k), (y, l) in itertools.combinations([(x, k) for x in range(5) for k in range(3)], 2):
        if x == y:
            continue
        p = np.cross(A[x][k], A[y][l]).conj()
        if np.linalg.norm(p) > 1e-9:
            structured.append(('special_%d%d_%d%d' % (x, k, y, l), p))
    say('structured directions:', len(structured))

    # Phase 1: Frobenius scan (cheap)
    worst = []
    for name, v in structured:
        f = frob2_all(G_of(v))
        worst.append((float(np.max(f)), name, v))
    for i in range(20000):
        z = rng.normal(size=3) + 1j * rng.normal(size=3)
        f = frob2_all(G_of(z))
        worst.append((float(np.max(f)), 'random_%d' % i, z))
    worst.sort(key=lambda r: -r[0])
    n_fail = sum(1 for r in worst if r[0] > 12.5)
    say('Frobenius scan: %d directions, %d with some word above 25/2; top 5:' % (len(worst), n_fail))
    for r in worst[:5]:
        say('   ', r[1], r[0])
    res['frob_scan_n'] = len(worst)
    res['frob_scan_n_fail'] = n_fail
    res['frob_scan_top'] = [(r[1], r[0]) for r in worst[:10]]

    # Phase 2: adversarial local maximization of the max-word Frobenius^2 over v
    def negf(p):
        return -float(np.max(frob2_all(G_of(v_from_params(p)))))
    best = []
    for s in range(40):
        p0 = rng.uniform(0, 2 * np.pi, size=4)
        r = minimize(negf, p0, method='Nelder-Mead', options={'xatol': 1e-9, 'fatol': 1e-12, 'maxiter': 4000})
        best.append((-r.fun, r.x))
    best.sort(key=lambda r: -r[0])
    say('adversarial Frobenius maximization (40 starts): best max-word Frobenius^2 =', best[0][0])
    res['frob_adversarial_best'] = best[0][0]
    res['frob_adversarial_top5'] = [b[0] for b in best[:5]]

    # Phase 3: exact single-word SDP margins at the worst directions, all words failing Frobenius
    cand = [(b[0], 'adv_%d' % i, v_from_params(b[1])) for i, b in enumerate(best[:8])] + \
           [(r[0], r[1], r[2]) for r in worst[:8]]
    sdp_rows = []
    global_min = (np.inf, None, None)
    for fval, name, v in cand:
        G = G_of(v)
        f = frob2_all(G)
        fail_idx = [i for i in range(243) if f[i] > 12.5]
        mins = (np.inf, None)
        for i in fail_idx:
            tval, st = word_margin(G, WORDS[i])
            if tval < mins[0]:
                mins = (tval, WORDS[i])
        sdp_rows.append({'name': name, 'max_frob2': float(np.max(f)), 'n_words_failing_frob': len(fail_idx),
                         'min_sdp_margin_over_failing_words': (None if mins[1] is None else mins[0]),
                         'argmin_word': mins[1], 'v': [[float(z.real), float(z.imag)] for z in v / np.linalg.norm(v)]})
        say('  ', name, 'maxF2=%.6f' % np.max(f), 'failing words=%d' % len(fail_idx),
            'min SDP margin over them =', mins[0], mins[1])
        if mins[0] < global_min[0]:
            global_min = (mins[0], name, mins[1])
        with open(os.path.join(OUT, 'orientation_check.json'), 'w') as fh:
            json.dump({**res, 'sdp_rows': sdp_rows}, fh, indent=1)
    # Phase 4: adversarial minimization of the SDP margin of the argmin word over v
    if global_min[2] is not None:
        wd = global_min[2]
        def margin_of(p):
            tval, st = word_margin(G_of(v_from_params(p)), wd)
            return tval
        bestm = (np.inf, None)
        for s in range(6):
            p0 = rng.uniform(0, 2 * np.pi, size=4)
            r = minimize(margin_of, p0, method='Nelder-Mead', options={'xatol': 1e-6, 'fatol': 1e-9, 'maxiter': 600})
            if r.fun < bestm[0]:
                bestm = (r.fun, r.x)
            say('   margin minimization start', s, '->', r.fun)
        res['adversarial_margin_min_word'] = wd
        res['adversarial_margin_min'] = bestm[0]
        vbest = v_from_params(bestm[1])
        # all 243 words at the adversarial G
        G = G_of(vbest)
        allm = [word_margin(G, WORDS[i])[0] for i in range(243)]
        res['adversarial_G_all_word_margins_min'] = float(np.min(allm))
        res['adversarial_G_v'] = [[float(z.real), float(z.imag)] for z in vbest / np.linalg.norm(vbest)]
        say('adversarial G: min SDP margin over all 243 words =', float(np.min(allm)))
    # Diagonal reference margins (Renner's own orientation)
    Gd = np.diag([1 - 2 * m, m, m])
    dm = [word_margin(Gd, WORDS[i])[0] for i in range(243)]
    res['diag_extreme_all_word_margins_min'] = float(np.min(dm))
    say('diagonal extreme G: min SDP margin over all 243 words =', float(np.min(dm)))
    GI = np.eye(3) / 3
    im = [word_margin(GI, WORDS[i])[0] for i in range(243)]
    res['I3_all_word_margins_min'] = float(np.min(im))
    say('G = I/3: min SDP margin over all 243 words =', float(np.min(im)))
    res['sdp_rows'] = sdp_rows
    res['elapsed_s'] = time.time() - t0
    with open(os.path.join(OUT, 'orientation_check.json'), 'w') as fh:
        json.dump(res, fh, indent=1, default=lambda o: o.tolist() if hasattr(o, 'tolist') else str(o))
    say('done in %.1f s' % (time.time() - t0))


if __name__ == '__main__':
    main()
