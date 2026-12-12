#!/usr/bin/env python3
"""Independent re-check of claim C7 (track A3): core 12 of the 5x8 CEGAR state is realizable
exactly at a state outside Astra's region (triangle violated), and blocked only by the region.

Own derivation (does not import or run any track script; only reads state.json as input).

Semantics (region_real.py docstring, read only): Alice bases phi_x Euclidean-orthonormal,
edge (x,i)-(y,j) means G-adjacency phi_{x,i}^* G phi_{y,j} = 0, G = diag(s^2).
Equivalent steered form: s_u = Lambda conj(phi_u) are K-orthonormal inside a setting
(K = G^{-1}) and Euclidean-orthogonal across an edge.  Both forms are checked below.

Parts
 1. core 12 edges read from state.json and compared with the claimed list.
 2. exact sympy facts about K (PD, minors, char poly, eigenvalues, K^{-1}, f(e1,e2)).
 3. exact construction of all 9 steered vectors from p = e1, q = e2 by my own elimination,
    exact check of K-orthonormality, all 6 edges, and pairwise non-parallel rays across settings.
 4. high-precision (mpmath, 60 digits) physical check: two-qutrit state sum_i s_i|ii>, Alice bases
    in the Schmidt basis, Bob conditional states orthogonal on every edge.
 5. exact characterization of realizability of core 12 over ALL spectra (derived by hand, see
    README.md), checked numerically (random complex orthonormal pairs + local maximization),
    and an independent direct least-squares realizer on the raw 6-edge system.
"""
import itertools
import json
import os
import sys
import time

import numpy as np
import sympy as sp
import mpmath as mp
from scipy.optimize import least_squares, minimize

HERE = os.path.dirname(os.path.abspath(__file__))
STATE = os.path.join(HERE, '..', '..', '..', 'state', 'cegar5x8', 'results', 'state.json')
PRELOAD = os.path.join(HERE, '..', '..', '..', 'state', 'cegar5x8', 'preload_cores.json')

OUT = {}


def part1():
    st = json.load(open(STATE))
    core = st['cores'][12]
    got = {frozenset((tuple(a), tuple(b))) for a, b in core}
    lab = {'A': 0, 'B': 1, 'C': 2}
    claimed_txt = ['A1-B1', 'A1-B2', 'A1-C2', 'B0-C1', 'B2-C1', 'B2-C2']
    claimed = set()
    for e in claimed_txt:
        u, w = e.split('-')
        claimed.add(frozenset(((lab[u[0]], int(u[1])), (lab[w[0]], int(w[1])))))
    info = st['core_info'][12]
    runs = st.get('runs', [])
    # is this exact edge set among the 165 preloaded (archived) cores?  (plain match, no symmetry)
    in_preload = None
    try:
        pre = json.load(open(PRELOAD))
        lst = pre['cores'] if isinstance(pre, dict) and 'cores' in pre else pre
        sets = []
        for c in lst:
            edges = c['edges'] if isinstance(c, dict) and 'edges' in c else c
            sets.append({frozenset((tuple(a), tuple(b))) for a, b in edges})
        in_preload = any(s == got for s in sets)
        n_pre = len(sets)
    except Exception as ex:  # noqa: BLE001
        n_pre = 'unreadable: %r' % ex
    res = {'n_cores_in_state': len(st['cores']), 'core12_raw': core, 'matches_claimed_edges': got == claimed,
           'n_edges': len(got), 'settings_used': sorted({v[0] for e in got for v in e}),
           'core_info_kind': info.get('kind'), 'core_info_exact': info.get('exact'),
           'core_info_best_state_s': info.get('state'), 'core_info_residual2': info.get('residual2'),
           'core_info_active': info.get('active'),
           'preloaded_count_per_runs': [r.get('preloaded') for r in runs],
           'n_preload_cores': n_pre, 'core12_equal_to_a_preloaded_core_plain': in_preload}
    OUT['part1_core'] = res
    print('[1]', json.dumps({k: v for k, v in res.items() if k != 'core12_raw'}))
    assert got == claimed
    return sorted(tuple(sorted(e)) for e in got)


def kn(v, K):
    return v / sp.sqrt(sp.nsimplify(sp.simplify((v.T * K * v)[0, 0])))


def part2_3(edges):
    r3 = sp.sqrt(3)
    K = sp.Matrix([[1, sp.Rational(2, 3), r3 / 2], [sp.Rational(2, 3), 1, r3 / 2], [r3 / 2, r3 / 2, 1]])
    assert K == K.T
    minors = [sp.simplify(K[:k, :k].det()) for k in (1, 2, 3)]
    lam = sp.symbols('lam')
    cp = sp.factor(sp.expand((lam * sp.eye(3) - K).det()))
    ev = sp.solve(sp.Poly((lam * sp.eye(3) - K).det(), lam), lam)
    ev = [sp.nsimplify(sp.radsimp(sp.simplify(e))) for e in ev]
    Ki = sp.simplify(K.inv())
    f = sp.simplify(Ki[1, 0] * K[0, 1])
    # Schmidt amplitudes: G = K^{-1} has eigenvalues 1/ev; s = sqrt(1/ev)
    g = sorted([sp.radsimp(1 / e) for e in ev], key=lambda z: -float(z))
    s = [sp.sqrt(z) for z in g]
    s_norm = [float(z / s[0]) for z in s]
    slack = sp.simplify(s[1] + s[2] - s[0])
    ratio = sp.radsimp(sp.simplify(s[0] / s[2]))
    res2 = {'K': str(K), 'leading_minors': [str(m) for m in minors], 'char_poly_det(lam I - K)': str(cp),
            'K_eigenvalues': [str(e) for e in ev], 'K_eigenvalues_float': [float(e) for e in ev],
            'Kinv': str(Ki), 'f(e1,e2)=(Kinv)_21*K_12': str(f),
            'G_eigenvalues=1/eig(K)': [str(z) for z in g],
            'schmidt_s_normalized_s1=1': s_norm, 'triangle_slack_exact': str(slack),
            'triangle_slack_float': float(slack), 's1_over_s3_exact': str(ratio), 's1_over_s3_float': float(ratio)}
    assert all(m > 0 for m in minors) and f == 1 and all(float(e) > 0 for e in ev)
    assert float(slack) < 0 and float(ratio) <= 26
    OUT['part2_K'] = res2
    print('[2]', json.dumps(res2))

    # ---- part 3: own elimination ----
    # edges A1-B1, A1-B2  => s_A1 _|_ s_B1, s_B2 (Euclid.) => s_A1 ∝ K s_B0
    # edges B0-C1, B2-C1  => s_C1 ∝ K s_B1 ;  edges B2-C1, B2-C2 => s_B2 ∝ K s_C0
    # remaining edge A1-C2 <=> s_B0 in span{K^-1 s_B2, K s_B1}
    e1, e2 = sp.Matrix([1, 0, 0]), sp.Matrix([0, 1, 0])
    p, q = e1, e2                      # p = s_B2 direction, q = K s_B1 direction (p _|_ q)
    B2 = p
    B1 = Ki * q
    assert sp.simplify((B2.T * K * B1)[0, 0]) == 0
    x, y = sp.symbols('x y')
    B0g = x * (Ki * B2) + y * (K * B1)
    eqs = [sp.simplify((B1.T * K * B0g)[0, 0]), sp.simplify((B2.T * K * B0g)[0, 0])]
    Mx = sp.Matrix([[sp.diff(e, x), sp.diff(e, y)] for e in eqs])
    detM = sp.simplify(Mx.det())
    ns = Mx.nullspace()
    assert detM == 0 and len(ns) == 1
    B0 = sp.simplify(ns[0][0] * (Ki * B2) + ns[0][1] * (K * B1))
    A1 = sp.simplify(K * B0)
    C1 = sp.simplify(K * B1)
    C0 = sp.simplify(Ki * B2)
    C2 = sp.simplify((K * C0).cross(K * C1))      # Euclid. _|_ K C0, K C1  <=>  K-orthogonal to C0, C1
    v = sp.Matrix([1, 2, 5])
    A0 = sp.simplify(v - (A1.T * K * v)[0, 0] / (A1.T * K * A1)[0, 0] * A1)
    A2 = sp.simplify((K * A0).cross(K * A1))
    S = {0: [A0, A1, A2], 1: [B0, B1, B2], 2: [C0, C1, C2]}
    S = {xx: [sp.simplify(kn(vv, K)) for vv in S[xx]] for xx in S}
    gram_ok = all(sp.simplify(S[xx][i].T * K * S[xx][j])[0, 0] == (1 if i == j else 0)
                  for xx in S for i in range(3) for j in range(3))
    edge_vals = {}
    for (u, w) in edges:
        val = sp.simplify((S[u[0]][u[1]].T * S[w[0]][w[1]])[0, 0])
        edge_vals['%s-%s' % ('ABC'[u[0]] + str(u[1]), 'ABC'[w[0]] + str(w[1]))] = str(val)
    edges_ok = all(v_ == '0' for v_ in edge_vals.values())
    # distinct rays across settings: no two vectors from different settings parallel
    par = []
    for x1, x2 in itertools.combinations(range(3), 2):
        for i in range(3):
            for j in range(3):
                cr = sp.simplify(S[x1][i].cross(S[x2][j]))
                if all(c == 0 for c in cr):
                    par.append(('ABC'[x1] + str(i), 'ABC'[x2] + str(j)))
    # extra orthogonalities (not required by the core) -- informative only
    extra = []
    for x1, x2 in itertools.combinations(range(3), 2):
        for i in range(3):
            for j in range(3):
                if sp.simplify((S[x1][i].T * S[x2][j])[0, 0]) == 0:
                    extra.append('ABC'[x1] + str(i) + '-' + 'ABC'[x2] + str(j))
    res3 = {'B0_unnormalized': str(B0.T), 'B1_unnormalized': str(B1.T), 'B2_unnormalized': str(B2.T),
            'A1_unnormalized': str(A1.T), 'C0_unnormalized': str(C0.T), 'C1_unnormalized': str(C1.T),
            'C2_unnormalized': str(C2.T), 'A0_unnormalized': str(A0.T), 'A2_unnormalized': str(A2.T),
            'K_orthonormal_exact': gram_ok, 'edge_values_exact': edge_vals, 'all_edges_zero_exact': edges_ok,
            'parallel_pairs_across_settings': par, 'all_cross_setting_orthogonal_pairs': extra}
    OUT['part3_exact_config'] = res3
    print('[3]', json.dumps(res3))
    assert gram_ok and edges_ok and not par
    return K, S


def part4(K, S, edges):
    mp.mp.dps = 60
    Km = mp.matrix([[mp.mpf(str(sp.N(K[i, j], 80))) for j in range(3)] for i in range(3)])
    lam, U = mp.eigsy(Km)
    s = [1 / mp.sqrt(lam[i]) for i in range(3)]
    Lam_inv = mp.diag([1 / si for si in s])
    nrm = mp.sqrt(sum(si ** 2 for si in s))
    amp = [si / nrm for si in s]                       # normalized two-qutrit state sum amp_i |ii>
    phi = {}
    for xx in S:
        phi[xx] = []
        for vv in S[xx]:
            sv = mp.matrix([mp.mpf(str(sp.N(vv[k], 80))) for k in range(3)])
            ph = Lam_inv * (U.T * sv)                  # Alice vector in Schmidt basis (real here)
            phi[xx].append(ph)
    orth = max(abs(sum(phi[xx][i][k] * phi[xx][j][k] for k in range(3)) - (1 if i == j else 0))
               for xx in phi for i in range(3) for j in range(3))
    # Bob conditional (unnormalized) states v = (<phi| x I)|psi> = sum_k amp_k conj(phi_k)|k>
    bob = {xx: [mp.matrix([amp[k] * phi[xx][i][k] for k in range(3)]) for i in range(3)] for xx in phi}
    edge_res = max(abs(sum(bob[u[0]][u[1]][k] * bob[w[0]][w[1]][k] for k in range(3))) for u, w in edges)
    gadj = max(abs(sum(phi[u[0]][u[1]][k] * s[k] ** 2 * phi[w[0]][w[1]][k] for k in range(3))) for u, w in edges)
    # probability that Alice gets each outcome in each setting sums to 1 (sanity of the state/bases)
    probs = {xx: [float(sum(bob[xx][i][k] ** 2 for k in range(3))) for i in range(3)] for xx in bob}
    ss = sorted([float(si) for si in s], reverse=True)
    res4 = {'mp_dps': 60, 'max_alice_orthonormality_defect': mp.nstr(orth, 5),
            'max_bob_conditional_overlap_on_edges': mp.nstr(edge_res, 5),
            'max_G_adjacency_residual_on_edges': mp.nstr(gadj, 5),
            'alice_outcome_probabilities': probs,
            'schmidt_amplitudes_normalized': [z / ss[0] for z in ss]}
    OUT['part4_physical_check'] = res4
    print('[4]', json.dumps(res4))


def F_val(p, q, g):
    """F(p,q) = (q^* G p)(p^* G^{-1} q) in G's eigenbasis, G = diag(g)."""
    return (np.conj(q) @ (g * p)) * (np.conj(p) @ (q / g))


def Fmax_formula(s):
    g = np.sort(np.asarray(s, float) ** 2)[::-1]
    al, be = g[0] / g[1], g[2] / g[1]
    return (al - 1) ** 2 * (1 - be) ** 2 / (16 * al * be)


def rand_pair(rng):
    Z = rng.normal(size=(3, 2)) + 1j * rng.normal(size=(3, 2))
    Q, _ = np.linalg.qr(Z)
    return Q[:, 0], Q[:, 1]


def pair_from(z):
    Z = (z[:6] + 1j * z[6:]).reshape(3, 2)
    Q, R = np.linalg.qr(Z)
    return Q[:, 0], Q[:, 1]


def part5():
    rng = np.random.default_rng(20261206)
    t0 = time.time()
    # (a) random spectra: sampled max of Re F never exceeds the formula; local max approaches it
    rows = []
    worst_excess = -np.inf
    for trial in range(40):
        s = np.sort(np.exp(rng.uniform(-2.5, 0, size=3)))[::-1]
        s = s / s[0]
        g = s ** 2
        fm = Fmax_formula(s)
        best_sample = -np.inf
        for _ in range(4000):
            p, q = rand_pair(rng)
            best_sample = max(best_sample, F_val(p, q, g).real)
        best_opt = -np.inf
        for st_ in range(12):
            z0 = rng.normal(size=12)
            r = minimize(lambda z: -F_val(*pair_from(z), g).real, z0, method='BFGS', options={'gtol': 1e-12})
            best_opt = max(best_opt, -r.fun)
        worst_excess = max(worst_excess, best_sample - fm, best_opt - fm)
        rows.append({'s': s.tolist(), 'Fmax_formula': fm, 'best_random': best_sample, 'best_local_opt': best_opt})
    # (b) exact value at the claimed K, symbolic
    r58 = sp.sqrt(58)
    al, be = (8 + r58) / 3, (8 - r58) / 3
    Fm_exact = sp.nsimplify(sp.simplify((al - 1) ** 2 * (1 - be) ** 2 / (16 * al * be)))
    # (c) closed triangle region (s1=1, s2+s3>=1, s3>=1/26, s3<=s2<=1): maximum of the formula on a grid
    best_region = 0.0
    arg = None
    for s2 in np.linspace(0.5, 1.0, 801):
        for s3 in np.linspace(max(1 / 26, 1 - s2), s2, 401):
            if s3 > s2 or s2 + s3 < 1 - 1e-15:
                continue
            v = Fmax_formula([1.0, s2, s3])
            if v > best_region:
                best_region, arg = v, (1.0, s2, s3)
    # also the whole closed triangle, without the 2m bound (s3 down to 1e-6)
    best_tri = 0.0
    for s2 in np.linspace(0.5, 1.0, 801):
        for s3 in np.concatenate([np.geomspace(1e-6, 0.5, 300), np.linspace(1 - s2, s2, 200)]):
            if s3 > s2 or s2 + s3 < 1 - 1e-15 or s3 <= 0:
                continue
            best_tri = max(best_tri, Fmax_formula([1.0, s2, s3]))
    core_corner = Fmax_formula([1.0, 25 / 26, 1 / 26])
    res5 = {'random_spectra_checked': len(rows), 'max_excess_over_formula(should be <=~1e-12)': worst_excess,
            'min_ratio_local_opt/formula': min(r_['best_local_opt'] / r_['Fmax_formula'] for r_ in rows
                                               if r_['Fmax_formula'] > 1e-9),
            'max_ratio_local_opt/formula': max(r_['best_local_opt'] / r_['Fmax_formula'] for r_ in rows
                                               if r_['Fmax_formula'] > 1e-9),
            'rows_first5': rows[:5],
            'Fmax_exact_at_claimed_K': str(Fm_exact), 'Fmax_float_at_claimed_K': float(Fm_exact),
            'max_Fmax_on_grid_region(m=13, closed triangle)': best_region, 'argmax': arg,
            'max_Fmax_on_grid_closed_triangle(any s3>0)': best_tri,
            'Fmax_at_core_info_best_state(1,25/26,1/26)': core_corner, 'seconds': time.time() - t0}
    OUT['part5_characterization'] = res5
    print('[5]', json.dumps({k: v for k, v in res5.items() if k != 'rows_first5'}))


def direct_realizer(s, edges, starts=60, seed=0):
    """Independent least-squares on the RAW system (Alice representation, complex):
    unknowns 3 complex 3x3 matrices; residuals: M_x^* M_x - I (all entries), phi_u^* G phi_w on edges."""
    rng = np.random.default_rng(seed)
    g = np.asarray(s, float) ** 2

    def unpack(z):
        Z = z[:27] + 1j * z[27:]
        return [Z[9 * x:9 * x + 9].reshape(3, 3) for x in range(3)]

    def res(z):
        M = unpack(z)
        out = []
        for x in range(3):
            D = M[x].conj().T @ M[x] - np.eye(3)
            out.extend(D.real.ravel())
            out.extend(D.imag.ravel())
        for u, w in edges:
            val = M[u[0]][:, u[1]].conj() @ (g * M[w[0]][:, w[1]])
            out.extend([val.real, val.imag])
        return np.array(out)

    best = np.inf
    for k in range(starts):
        z0 = rng.normal(size=54) * 0.6
        r = least_squares(res, z0, method='trf', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
        best = min(best, float(np.sum(r.fun ** 2)))
        if best < 1e-26:
            break
    return best


def part6(edges):
    t0 = time.time()
    # spectra chosen relative to the exact boundary Fmax = 1 (s1=1, s3 fixed, s2 scanned)
    out = []
    claimed = [1.0, 0.43830748005030196, 0.15685997268129914]
    cases = [('claimed_K', claimed), ('core_info_corner', [1.0, 25 / 26, 1 / 26]),
             ('closed_triangle_point', [1.0, 0.7, 0.3]), ('max_entangled', [1, 1, 1])]
    # boundary-bracketing pair along s3 = 0.15: find s2 values with Fmax = 1.1 and 0.9
    from scipy.optimize import brentq
    s3 = 0.15
    for target in (1.1, 0.9):
        # Fmax along s2 in (s3, 1) is unimodal-ish; take root on the branch near s2 ~ 0.44
        fun = lambda s2: Fmax_formula([1.0, s2, s3]) - target
        grid = np.linspace(s3 + 1e-4, 1 - 1e-4, 2000)
        vals = [fun(x_) for x_ in grid]
        i = int(np.argmax(vals))
        s2 = brentq(fun, grid[i], 1 - 1e-4) if vals[i] > 0 else None
        if s2 is not None:
            cases.append(('Fmax=%.1f_s3=0.15' % target, [1.0, s2, s3]))
    for name, s in cases:
        b = direct_realizer(s, edges, starts=40 if name != 'claimed_K' else 20, seed=7)
        sl = s[1] + s[2] - s[0]
        out.append({'case': name, 's': list(map(float, s)), 'Fmax_formula': Fmax_formula(s),
                    'triangle_slack': sl, 'least_squared_residual_direct': b})
        print('[6]', out[-1], flush=True)
    OUT['part6_direct_realizer'] = {'cases': out, 'seconds': time.time() - t0,
                                    'note': 'scipy least_squares trf, complex Alice-representation unknowns, '
                                            'random starts; numerical cross-check of the exact characterization'}


if __name__ == '__main__':
    edges = part1()
    K, S = part2_3(edges)
    part4(K, S, edges)
    part5()
    if '--no-direct' not in sys.argv:
        part6(edges)
    json.dump(OUT, open(os.path.join(HERE, 'verify_c7_results.json'), 'w'), indent=1, default=str)
    print('written', os.path.join(HERE, 'verify_c7_results.json'))
