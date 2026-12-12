"""(b) the 820 pairs of the 41-word clique (clique.json),
(c) every set certified in cert_P435.json: the 7,182 listed pairs and the
    inclusion-minimal heavy cliques of the remaining (compatible) pairs, which
    are re-enumerated here with own code (and cross-checked by brute force for
    sizes 2 and 3),
(d) all 729 single words at G = I (expected feasible; an explicit nonnegative
    rank-one decomposition is extracted by NNLS and its residual reported).
All decided with oracle.py (HiGHS LP + cutting planes, exact certificates),
testing every set (no orbit reduction); orbit counts under the independently
computed 36-element group are reported for comparison with the track."""
import os
for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[k] = '1'
import itertools
import json
import time
from collections import Counter

import numpy as np
from scipy.optimize import nnls, least_squares


def primal_ls(G, E, seeds=8):
    """Second, primal method (Burer-Monteiro nonlinear least squares):
    I = sum_v s_v^2 v v^dag + sum_a U_a Y_a Y_a^dag U_a^dag over the eligible
    lines v and planes a^perp of E.  Every term is PSD and eligible by
    construction; returns the smallest residual (Frobenius) found."""
    Ls = [g for g in range(G.nl) if (E >> g) & 1]
    Ps = [g - G.nl for g in range(G.nl, G.ng) if (E >> g) & 1]
    VV = [np.outer(G.flines[g], G.flines[g].conj()) for g in Ls]
    UU = [G.fplanes[p] for p in Ps]
    nL = len(Ls)

    def build(x):
        M = np.zeros((3, 3), dtype=complex)
        for k in range(nL):
            M += x[k] ** 2 * VV[k]
        off = nL
        for U in UU:
            y = x[off:off + 8]
            off += 8
            Y = (y[0:4] + 1j * y[4:8]).reshape(2, 2)
            M += U @ Y @ Y.conj().T @ U.conj().T
        return M

    def resid(x):
        D = build(x) - np.eye(3)
        return np.array([D[0, 0].real, D[1, 1].real, D[2, 2].real,
                         D[0, 1].real, D[0, 2].real, D[1, 2].real,
                         D[0, 1].imag, D[0, 2].imag, D[1, 2].imag]) * np.array([1, 1, 1] + [np.sqrt(2)] * 6)

    best = np.inf
    for seed in range(seeds):
        rng = np.random.default_rng(seed)
        x0 = rng.normal(size=nL + 8 * len(UU)) * 0.3
        r = least_squares(resid, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=5000)
        best = min(best, float(np.linalg.norm(resid(r.x))))
        if best < 1e-12:
            break
    return best

import geom
import oracle

TRACK = '../../../e57/unresolved/'


def canon(mask, wps):
    best = None
    bl = []
    m = mask
    while m:
        low = m & -m
        bl.append(low.bit_length() - 1)
        m ^= low
    for wp in wps:
        x = 0
        for w in bl:
            x |= 1 << wp[w]
        if best is None or x < best:
            best = x
    return best


def main():
    t0 = time.time()
    G = geom.Geo()
    O = oracle.Oracle(G)
    wps = json.load(open('sym_group.json'))['word_perms']
    out = {}

    # ---------------- (b) clique pairs ----------------
    cl = json.load(open(TRACK + 'clique.json'))['clique']
    assert len(cl) == 41 and len(set(cl)) == 41
    res = Counter()
    feas_pairs = []
    for w1, w2 in itertools.combinations(cl, 2):
        E = G.elig((1 << w1) | (1 << w2))
        st, d = O.decide(E)
        res[st] += 1
        if st != 'infeasible-exact':
            feas_pairs.append([w1, w2, st, d])
    print('RESULT (b): clique pairs %d, outcomes %s  %.0fs' % (820, dict(res), time.time() - t0), flush=True)
    out['b_clique_pairs'] = {'n_pairs': 820, 'outcomes': dict(res), 'not_certified': feas_pairs}

    # ---------------- (c) cert_P435 sets ----------------
    d = json.load(open(TRACK + 'cert_P435.json'))
    S = [G.widx[tuple(w)] for w in d['test_set']]
    wts, U = d['weights'], d['U']
    n = len(S)
    listed = set()
    for i, j in d['incompatible_pairs']:
        listed.add((min(i, j), max(i, j)))
    assert len(listed) == len(d['incompatible_pairs']) == 7182
    adj = [[False] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j and (min(i, j), max(i, j)) not in listed:
                adj[i][j] = True
    # own enumeration of inclusion-minimal cliques of weight > U (compatible graph)
    heavy = []

    def ext(K, wK, cand):
        for idx, v in enumerate(cand):
            K2 = K + [v]
            w2 = wK + wts[v]
            if w2 > U:
                if all(w2 - wts[k] <= U for k in K2):
                    heavy.append(tuple(K2))
                continue
            ext(K2, w2, [u for u in cand[idx + 1:] if adj[v][u]])
    ext([], 0, list(range(n)))
    # brute-force cross-check for sizes 2 and 3
    bf = set()
    for i, j in itertools.combinations(range(n), 2):
        if adj[i][j] and wts[i] + wts[j] > U:
            bf.add((i, j))
    for i, j, k in itertools.combinations(range(n), 3):
        if adj[i][j] and adj[i][k] and adj[j][k]:
            w = wts[i] + wts[j] + wts[k]
            if w > U and all(w - wts[x] <= U for x in (i, j, k)):
                bf.add((i, j, k))
    heavy_small = set(h for h in heavy if len(h) <= 3)
    print('heavy minimal cliques (own DFS): %d, size hist %s; brute force sizes 2-3: %d, agree: %s'
          % (len(heavy), sorted(Counter(len(h) for h in heavy).items()), len(bf), bf == heavy_small), flush=True)
    sets = [[S[i], S[j]] for i, j in sorted(listed)] + [[S[i] for i in h] for h in heavy]
    res = Counter()
    notc = []
    reps = set()
    for s in sets:
        m = sum(1 << w for w in s)
        reps.add(canon(m, wps))
        st, dd = O.decide(G.elig(m))
        res[st] += 1
        if st != 'infeasible-exact':
            notc.append([s, st, dd])
    # weights sanity: total and per-orbit
    print('RESULT (c): sets %d (%d pairs + %d heavy), orbit reps under own group %d, outcomes %s, total weight %d, U %d  %.0fs'
          % (len(sets), len(listed), len(heavy), len(reps), dict(res), sum(wts), U, time.time() - t0), flush=True)
    out['c_P435'] = {'n_sets': len(sets), 'n_pairs': len(listed), 'n_heavy': len(heavy),
                     'heavy_size_hist': sorted(Counter(len(h) for h in heavy).items()),
                     'bruteforce_size2_3_agree': bf == heavy_small, 'n_orbit_reps_own_group': len(reps),
                     'outcomes': dict(res), 'not_certified': notc, 'total_weight': sum(wts), 'U': U}

    # ---------------- (d) single words ----------------
    res = Counter()
    worst_resid = 0.0
    worst_ls = 0.0
    bad = []
    for w in range(G.nw):
        E = G.elig_by_word[w]
        O.cache.pop(E, None)
        st, dd = O.decide(E)
        res[st] += 1
        ls = primal_ls(G, E)
        worst_ls = max(worst_ls, ls)
        if st == 'feasible':
            R = np.array(O.last_rows)
            c = np.array([1, 1, 1, 0, 0, 0, 0, 0, 0.])
            mu, rn = nnls(R.T, c)
            worst_resid = max(worst_resid, rn)
        else:
            bad.append([w, st, dd, ls])
        if (w + 1) % 100 == 0:
            print('  (d) %d words: %s worst LS residual %.2e  %.0fs' % (w + 1, dict(res), worst_ls, time.time() - t0), flush=True)
    print('RESULT (d): words %d, LP outcomes %s, worst NNLS residual of LP rank-one decompositions %.2e, '
          'worst primal least-squares residual over all 729 words %.2e  %.0fs'
          % (G.nw, dict(res), worst_resid, worst_ls, time.time() - t0), flush=True)
    out['d_words'] = {'n_words': G.nw, 'lp_outcomes': dict(res), 'worst_nnls_residual_lp_feasible': worst_resid,
                      'worst_primal_ls_residual_all_words': worst_ls, 'lp_not_feasible': bad}
    out['oracle_stats'] = O.stats
    out['n_certificates'] = len(O.certs)
    out['seconds'] = time.time() - t0
    json.dump(out, open('res_bcd.json', 'w'), indent=1)


if __name__ == '__main__':
    main()
