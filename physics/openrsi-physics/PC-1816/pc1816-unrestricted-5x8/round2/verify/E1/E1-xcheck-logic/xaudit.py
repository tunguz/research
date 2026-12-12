"""Audit of claim E1-xcheck (instrumented re-run of the cvxpy cross-checks).

For every set T claimed NOT excludable at G = I we
  (1) replicate povm_check.Cone.feasible exactly (same rank shortcut, same
      cvxpy+Clarabel model) but RECORD the cvxpy status / exception, because
      Cone.feasible maps exceptions and every non-optimal status to "not
      feasible" -- a solver failure would be silently counted as infeasible;
  (2) independently solve the Farkas dual
          min Tr H  s.t.  -I <= H <= I,  v^dag H v >= 0 (lines of E),
                           U^dag H U >= 0 (planes of E)
      and check the returned H in numpy: with delta = max(0, -min constraint
      value), H + delta*I is a valid separator iff Tr H + 3 delta < 0.
      This does not trust any solver status.
For the 729 single words (claimed excludable) we record the status and the
primal residual of the decomposition I = sum c v v^dag + sum U X U^dag.

Usage:
  xaudit.py p435                 all 7326 sets of cert_P435 (no orbit reduction)
  xaudit.py clique               820 clique pairs + 729 single words
  xaudit.py min6 PART NPARTS NSAMPLE   orbit reps of the minimal closed 6-sets
                                 (this part) + NSAMPLE random non-rep sets
"""
import json
import os
import random
import sys
import time
import warnings

warnings.filterwarnings('ignore')
os.environ.setdefault('OMP_NUM_THREADS', '1')
TR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
sys.path.insert(0, TR)
import numpy as np  # noqa: E402
import cvxpy as cp  # noqa: E402
import core  # noqa: E402
import povm_check as PC  # noqa: E402

eng = core.Engine()
cone = PC.Cone(eng.C, None)
assert cone.masks == eng.masks
NG = len(cone.masks)
NL = cone.nl


def E_of(T):
    E = 0
    for g, m in enumerate(cone.masks):
        if (T & ~m) == 0:
            E |= 1 << g
    return E


def cone_replica(E, want_solution=False):
    """Exact replica of povm_check.Cone.feasible (G = I), returning
    (ok, status, info)."""
    idx = [g for g in range(NG) if (E >> g) & 1]
    Ls = [g for g in idx if g < NL]
    Ps = [g - NL for g in idx if g >= NL]
    if not idx:
        return False, 'empty', None
    span = [cone.lines[g] for g in Ls] + [v for p in Ps for v in cone.planes[p].T]
    if np.linalg.matrix_rank(np.array(span), tol=1e-8) < 3:
        return False, 'rank<3', None
    c = cp.Variable(len(Ls), nonneg=True) if Ls else None
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
    expr = 0
    if Ls:
        expr = expr + sum(c[q] * np.outer(cone.lines[g], cone.lines[g].conj()) for q, g in enumerate(Ls))
    for X, p in zip(Xs, Ps):
        U = cone.planes[p]
        expr = expr + U @ X @ U.conj().T
    cons = [expr == cone.G] + [X >> 0 for X in Xs]
    prob = cp.Problem(cp.Minimize(0), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
        st = prob.status
        ok = st in ('optimal', 'optimal_inaccurate')
    except Exception as e:  # noqa: BLE001
        return False, 'EXCEPTION:' + type(e).__name__, None
    info = None
    if ok and want_solution:
        M = np.zeros((3, 3), dtype=complex)
        cmin = 0.0
        if Ls:
            cv = np.asarray(c.value).ravel()
            cmin = float(cv.min())
            for q, g in enumerate(Ls):
                M += cv[q] * np.outer(cone.lines[g], cone.lines[g].conj())
        xmin = 0.0
        for X, p in zip(Xs, Ps):
            U = cone.planes[p]
            Xv = X.value
            xmin = min(xmin, float(np.linalg.eigvalsh((Xv + Xv.conj().T) / 2)[0]))
            M += U @ Xv @ U.conj().T
        info = {'residual': float(np.abs(M - np.eye(3)).max()), 'cmin': cmin, 'xmin': xmin,
                'nlines': len(Ls), 'nplanes': len(Ps)}
    return ok, st, info


def dual_cert(E):
    """Farkas dual; returns dict with tr, delta, certified flag (numpy check)."""
    idx = [g for g in range(NG) if (E >> g) & 1]
    if not idx:
        return {'certified': True, 'tr': -3.0, 'delta': 0.0, 'margin': 3.0, 'status': 'empty'}
    H = cp.Variable((3, 3), hermitian=True)
    I3 = np.eye(3)
    cons = [H + I3 >> 0, I3 - H >> 0]
    for g in idx:
        if g < NL:
            v = cone.lines[g]
            V = np.outer(v.conj(), v)          # Tr(V^T-like) : v^dag H v = sum conj(v_i) H_ij v_j
            cons.append(cp.real(cp.sum(cp.multiply(V, H))) >= 0)
        else:
            U = cone.planes[g - NL]
            cons.append(U.conj().T @ H @ U >> 0)
    prob = cp.Problem(cp.Minimize(cp.real(cp.trace(H))), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception as e:  # noqa: BLE001
        return {'certified': False, 'status': 'EXCEPTION:' + type(e).__name__}
    if H.value is None:
        return {'certified': False, 'status': prob.status}
    Hv = np.asarray(H.value)
    Hv = (Hv + Hv.conj().T) / 2
    tr = float(np.trace(Hv).real)
    vals = []
    for g in idx:
        if g < NL:
            v = np.asarray(cone.lines[g])
            vals.append(float(np.vdot(v, Hv @ v).real / np.vdot(v, v).real))
        else:
            U = np.asarray(cone.planes[g - NL])
            K = U.conj().T @ Hv @ U
            vals.append(float(np.linalg.eigvalsh((K + K.conj().T) / 2)[0]))
    delta = max(0.0, -min(vals))
    margin = -(tr + 3 * delta)
    return {'certified': margin > 1e-6, 'tr': tr, 'delta': delta, 'margin': margin, 'status': prob.status}


def audit_sets(sets, label):
    t = time.time()
    stat = {}
    n_ok = 0
    n_cert = 0
    min_margin = 1e9
    bad = []
    for i, T in enumerate(sets):
        E = E_of(T)
        ok, st, _ = cone_replica(E)
        stat[st] = stat.get(st, 0) + 1
        n_ok += ok
        d = dual_cert(E)
        if d['certified']:
            n_cert += 1
            min_margin = min(min_margin, d['margin'])
        else:
            bad.append({'T': hex(T), 'replica_status': st, 'dual': d})
        if ok:
            bad.append({'T': hex(T), 'replica_status': st, 'feasible': True})
    r = {'label': label, 'n_sets': len(sets), 'replica_status_counts': stat,
         'replica_feasible': n_ok, 'dual_certified': n_cert, 'min_dual_margin': min_margin,
         'problems': bad[:50], 'n_problems': len(bad), 'time_s': time.time() - t}
    print(json.dumps({k: v for k, v in r.items() if k != 'problems'}), flush=True)
    return r


def mode_p435():
    d = json.load(open(os.path.join(TR, 'cert_P435.json')))
    widx = {tuple(w): i for i, w in enumerate(eng.C.words)}
    S = [widx[tuple(w)] for w in d['test_set']]
    wts, U = d['weights'], d['U']
    pairs = [tuple(p) for p in d['incompatible_pairs']]
    orient = sum(1 for i, j in pairs if i < j)
    listed = set((min(i, j), max(i, j)) for i, j in pairs)
    n = len(S)
    adj = [0] * n
    for i in range(n):
        for j in range(n):
            if i != j and (min(i, j), max(i, j)) not in listed:
                adj[i] |= 1 << j
    heavy = []

    def rec(Cl, ws, mw, P):
        while P:
            low = P & -P
            v = low.bit_length() - 1
            P ^= low
            w2, m2 = ws + wts[v], min(mw, wts[v])
            if w2 > U:
                if w2 - m2 <= U:
                    heavy.append(Cl + [v])
                continue
            rec(Cl + [v], w2, m2, P & adj[v])
    rec([], 0, 10 ** 9, (1 << n) - 1)
    # independent brute-force check of heavy cliques: all minimal heavy cliques have size <= ?
    # (weights >= 1, U = 24, max weight 24 -> any heavy clique needs >= 2 elements; pairs of weight > 24
    # are listed incompatible or form heavy pairs) -- recompute minimal heavy cliques of size 2 and 3 by brute force
    import itertools
    comp = lambda i, j: (min(i, j), max(i, j)) not in listed  # noqa: E731
    bf = []
    for i, j in itertools.combinations(range(n), 2):
        if comp(i, j) and wts[i] + wts[j] > U:
            bf.append((i, j))
    bf3 = []
    for i, j, k in itertools.combinations(range(n), 3):
        if comp(i, j) and comp(i, k) and comp(j, k):
            w = wts[i] + wts[j] + wts[k]
            if w > U and w - min(wts[i], wts[j], wts[k]) <= U:
                bf3.append((i, j, k))
    # 4-cliques: any minimal heavy 4-clique would need a light 3-clique of weight <= U whose extension is > U
    bf4 = 0
    light3 = [(i, j, k) for i, j, k in itertools.combinations(range(n), 3)
              if comp(i, j) and comp(i, k) and comp(j, k) and wts[i] + wts[j] + wts[k] <= U]
    for (i, j, k) in light3:
        for l in range(k + 1, n):
            if comp(i, l) and comp(j, l) and comp(k, l):
                w = wts[i] + wts[j] + wts[k] + wts[l]
                if w > U and w - min(wts[i], wts[j], wts[k], wts[l]) <= U:
                    bf4 += 1
    sizes = {}
    for K in heavy:
        sizes[len(K)] = sizes.get(len(K), 0) + 1
    sets = [(1 << S[i]) | (1 << S[j]) for i, j in listed] + [sum(1 << S[i] for i in K) for K in heavy]
    out = {'pairs_listed': len(pairs), 'pairs_with_i_lt_j': orient, 'distinct_pairs': len(listed),
           'heavy_minimal_cliques': len(heavy), 'heavy_size_hist': sizes,
           'bruteforce_heavy_pairs': len(bf), 'bruteforce_minimal_heavy_triples': len(bf3),
           'bruteforce_minimal_heavy_4cliques_from_light_triples': bf4,
           'test_set_size': n, 'total_weight': sum(wts), 'U': U,
           'weights_by_orbit': sorted(set((eng.worb[S[i]], wts[i]) for i in range(n)))}
    # orbit reps (same canonical form as xcheck_P435)
    reps = {}
    for m in sets:
        key = min(eng.apply_wperm(m, p) for p in eng.wperms)
        reps.setdefault(key, m)
    out['orbit_reps'] = len(reps)
    out['n_sets'] = len(sets)
    print(json.dumps(out), flush=True)
    r = audit_sets(sets, 'P435 all sets (no orbit reduction)')
    out['audit'] = r
    json.dump(out, open('xaudit_p435.json', 'w'), indent=1)


def mode_clique():
    import itertools
    cl = json.load(open(os.path.join(TR, 'clique.json')))['clique']
    out = {'clique_size': len(cl), 'clique_distinct': len(set(cl))}
    pairs = [(1 << a) | (1 << b) for a, b in itertools.combinations(cl, 2)]
    out['n_pairs'] = len(pairs)
    out['audit_pairs'] = audit_sets(pairs, 'clique pairs')
    t = time.time()
    stat = {}
    worst = {'residual': 0.0, 'cmin': 0.0, 'xmin': 0.0}
    nfeas = 0
    notfeas = []
    for w in range(eng.nb):
        E = E_of(1 << w)
        ok, st, info = cone_replica(E, want_solution=True)
        stat[st] = stat.get(st, 0) + 1
        if ok:
            nfeas += 1
            worst['residual'] = max(worst['residual'], info['residual'])
            worst['cmin'] = min(worst['cmin'], info['cmin'])
            worst['xmin'] = min(worst['xmin'], info['xmin'])
        else:
            notfeas.append(w)
    out['words'] = {'n': eng.nb, 'feasible': nfeas, 'status_counts': stat, 'worst_primal': worst,
                    'not_feasible': notfeas, 'time_s': time.time() - t}
    print(json.dumps(out['words']), flush=True)
    json.dump(out, open('xaudit_clique.json', 'w'), indent=1)


def mode_min6(part, nparts, nsample):
    d = json.load(open('repro/closed_S_2-4-6_k6.json'))
    mins = [int(h, 16) for h in d['minimal']]
    reps = {}
    for T in mins:
        key = min(eng.apply_wperm(T, wp) for wp in eng.wperms)
        reps.setdefault(key, T)
    keys = sorted(reps)
    mine = keys[part::nparts]
    out = {'n_minimal': len(mins), 'n_orbit_reps': len(keys), 'part': part, 'nparts': nparts,
           'sizes': sorted(set(T.bit_count() for T in mins))}
    S72 = eng.orbmask[2] | eng.orbmask[4] | eng.orbmask[6]
    out['all_within_S72'] = all((T & ~S72) == 0 for T in mins)
    out['audit_reps'] = audit_sets(mine, 'min6 orbit reps part %d/%d' % (part, nparts))
    rng = random.Random(12345 + part)
    repset = set(reps.values())
    nonrep = [T for T in mins if T not in repset]
    smp = rng.sample(nonrep, min(nsample, len(nonrep)))
    out['audit_sample_nonreps'] = audit_sets(smp, 'min6 random non-representatives part %d' % part)
    json.dump(out, open('xaudit_min6_part%d.json' % part, 'w'), indent=1)


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'p435':
        mode_p435()
    elif mode == 'clique':
        mode_clique()
    elif mode == 'min6':
        mode_min6(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
