#!/usr/bin/env python3
"""Uniform (any-state) lower bound by geometry-free pricing: orbital B&B over
generators (as gf_bb3.py) with CONSERVATIVE meeting decisions.

Claim decided: no closed word set T with cone(elig T) meeting W_A has
mu(T) >= tau.  Then at every state each Bob setting excludes mu-weight < tau,
so at least sum(mu)/tau settings are needed.  W_A (108 words, closed under
the group) contains W, so 'misses W_A' implies 'misses W'.

mode 'status': a set misses W_A only if Clarabel returns PrimalInfeasible
  for {G in W_A, Tr G = 1, G in cone(E)}; any other status counts as meeting.
mode 'dist'  : a set misses W_A only if the Frobenius distance between
  cone(E) and {G in W_A, Tr G = 1} (min over both) is > margin (default 1e-6);
  the distance is recorded.
Every set declared missing is written to OUT.nomeet.jsonl (for certification).
Usage: gf_bb5.py mu.npy tau out.json mode [minutes]"""
import json, sys, time
import numpy as np
from fl_common import *


def dist_problem(S, E, A):
    """min t: || G - sum_l c_l v v^* - sum_p U X U^* ||_F <= t, G in W_A, Tr G = 1."""
    import clarabel
    from scipy import sparse
    P = GProblem(S)
    for w in A:
        P.add_word(w)
    # build W_A part through GProblem internals, then append the cone(E) with a slack SOC
    gl = S.gen_list(E)
    Ls = [g for g in gl if g < S.nl]; Ps = [g - S.nl for g in gl if g >= S.nl]
    M = np.zeros((9, len(Ls) + 4 * len(Ps)))
    if Ls:
        M[:, :len(Ls)] = S.line_vec[Ls].T
    for q, p in enumerate(Ps):
        M[:, len(Ls) + 4 * q: len(Ls) + 4 * q + 4] = S.plane_blocks[p]
    return P, M, len(Ls), len(Ps)


def solve_dist(S, E, A):
    import clarabel
    from scipy import sparse
    P, M, nL, nP = dist_problem(S, E, A)
    # variables: g(9) | word blocks | c(nL) | planeE(4nP) | t
    nwb = sum(Mb.shape[1] for Mb, _, _ in P.blocks)
    nx = 9 + nwb + nL + 4 * nP + 1
    oc = 9 + nwb; op = oc + nL; ot = op + 4 * nP
    zero_rows, zb = [], []
    r = np.zeros(nx); r[:3] = 1; zero_rows.append(r); zb.append(1.0)
    off = 9
    for Mb, _, _ in P.blocks:
        k = Mb.shape[1]
        R = np.zeros((9, nx)); R[:, :9] = np.eye(9); R[:, off:off + k] = -Mb
        zero_rows.extend(list(R)); zb.extend([0.0] * 9); off += k
    Arows = [np.array(zero_rows)]; b = [np.array(zb)]; cones = [clarabel.ZeroConeT(len(zb))]
    soc = []
    off = 9
    for Mb, nL_, nP_ in P.blocks:
        for q in range(nP_):
            o = off + 4 * q
            A3 = np.zeros((4, nx)); A3[0, o] = -1; A3[0, o + 1] = -1; A3[1, o] = -1; A3[1, o + 1] = 1; A3[2, o + 2] = -2; A3[3, o + 3] = -2
            soc.append(A3)
        off += Mb.shape[1]
    for q in range(nP):
        o = op + 4 * q
        A3 = np.zeros((4, nx)); A3[0, o] = -1; A3[0, o + 1] = -1; A3[1, o] = -1; A3[1, o + 1] = 1; A3[2, o + 2] = -2; A3[3, o + 3] = -2
        soc.append(A3)
    if nL:
        An = np.zeros((nL, nx)); An[:, oc:oc + nL] = -np.eye(nL)
        Arows.append(An); b.append(np.zeros(nL)); cones.append(clarabel.NonnegativeConeT(nL))
    for A3 in soc:
        Arows.append(A3); b.append(np.zeros(4)); cones.append(clarabel.SecondOrderConeT(4))
    # (t, g - M x) in SOC(10)
    A10 = np.zeros((10, nx)); A10[0, ot] = -1
    A10[1:, :9] = -np.eye(9)
    A10[1:, oc:oc + nL + 4 * nP] = M
    Arows.append(A10); b.append(np.zeros(10)); cones.append(clarabel.SecondOrderConeT(10))
    A_ = sparse.csc_matrix(np.vstack(Arows)); bb = np.concatenate(b)
    q = np.zeros(nx); q[ot] = 1.0
    st = clarabel.DefaultSettings(); st.verbose = False
    st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10; st.max_iter = 400
    sol = clarabel.DefaultSolver(sparse.csc_matrix((nx, nx)), q, A_, bb, cones, st).solve()
    return str(sol.status), (float(sol.x[ot]) if sol.x is not None and len(sol.x) else None)


def main():
    mu = np.load(sys.argv[1]); tau = float(sys.argv[2]); out = sys.argv[3]; mode = sys.argv[4]
    minutes = float(sys.argv[5]) if len(sys.argv) > 5 else 120
    margin = 1e-6
    S = Setup(); sym = S.symmetries()
    for s in sym:
        assert np.allclose(mu[s['word_perm']], mu), 'mu not invariant'
    A = json.load(open('w_map.jsonl.active.json'))
    Aset = set(A)
    assert all(int(s['word_perm'][w]) in Aset for s in sym for w in A)
    gp = [s['gen_perm'] for s in sym]
    Q = np.nonzero(mu > 1e-12)[0]
    muQ = mu[Q]
    hitQ = S.mask_bool[:, Q]
    fcI = FastCone(S, np.eye(3))
    ALL = (1 << S.ng) - 1
    cache = {}
    meet_list, nomeet_list = [], []
    stats = {'sdp': 0, 'fast': 0, 'nodes': 0, 'leaves': 0, 'forced': 0, 'pruned_bound': 0, 'status': {}, 'min_margin': None}
    nm_file = open(out + '.nomeet.jsonl', 'w')

    def wmeet(E):
        r = cache.get(E)
        if r is not None:
            return r
        for F in nomeet_list:
            if E & ~F == 0:
                cache[E] = False; return False
        for F in meet_list:
            if F & ~E == 0:
                cache[E] = True; return True
        if fcI.feasible(E):
            stats['fast'] += 1
            cache[E] = True; meet_list.append(E); return True
        gl = S.gen_list(E)
        span = [S.lines[g] for g in gl if g < S.nl] + [v for g in gl if g >= S.nl for v in S.planes[g - S.nl].T]
        if not span or np.linalg.matrix_rank(np.array(span), tol=1e-8) < 3:
            cache[E] = False; nomeet_list.append(E)
            nm_file.write(json.dumps({'gens': gl, 'why': 'rank<3'}) + '\n')
            return False
        stats['sdp'] += 1
        if mode == 'status':
            P = GProblem(S); P.add_cone(E)
            for w in A: P.add_word(w)
            st, G, obj, sol = P.solve(D=None, max_iter=400)
            stats['status'][st] = stats['status'].get(st, 0) + 1
            ok = not (st == 'PrimalInfeasible')
            rec = {'gens': gl, 'why': st}
        else:
            st, d = solve_dist(S, E, A)
            stats['status'][st] = stats['status'].get(st, 0) + 1
            ok = not (st == 'Solved' and d is not None and d > margin)
            if not ok:
                stats['min_margin'] = d if stats['min_margin'] is None else min(stats['min_margin'], d)
            rec = {'gens': gl, 'why': st, 'dist': d}
        cache[E] = ok
        if ok:
            meet_list.append(E)
        else:
            nomeet_list.append(E)
            nm_file.write(json.dumps(rec) + '\n'); nm_file.flush()
        return ok

    def orbit(g, H):
        return set(gp[h][g] for h in H)

    t0 = time.time()
    best = 0.0
    leaves_over = []
    stack = [(0, 0, tuple(range(len(sym))))]
    timed_out = False
    while stack:
        K, X, H = stack.pop()
        E = ALL & ~X
        TK = np.ones(len(Q), dtype=bool)
        for g in S.gen_list(K):
            TK &= hitQ[g]
        b = float(muQ[TK].sum())
        if b < tau - 1e-12:
            stats['pruned_bound'] += 1
            continue
        changed = True
        while changed and b >= tau - 1e-12:
            changed = False
            for g in S.gen_list(E & ~K):
                if not (~hitQ[g] & TK).any():
                    continue
                if not wmeet(E & ~(1 << g)):
                    for g2 in orbit(g, H):
                        if not (K >> g2) & 1:
                            K |= 1 << g2; TK &= hitQ[g2]; stats['forced'] += 1
                    b = float(muQ[TK].sum()); changed = True
                    if b < tau - 1e-12:
                        break
        if b < tau - 1e-12:
            stats['pruned_bound'] += 1
            continue
        stats['nodes'] += 1
        if time.time() - t0 > minutes * 60:
            timed_out = True
            break
        fl = S.gen_list(E & ~K)
        cut = (~hitQ[fl][:, TK]) @ muQ[TK] if fl else np.zeros(0)
        if not fl or cut.max() <= 1e-15:
            stats['leaves'] += 1
            best = max(best, b)
            leaves_over.append([b, S.gen_list(E)])
            continue
        g = fl[int(np.argmax(cut))]
        orb = orbit(g, H)
        Hg = tuple(h for h in H if gp[h][g] == g)
        stack.append((K | (1 << g), X, Hg))
        Xr = X
        for g2 in orb:
            Xr |= 1 << g2
        if wmeet(ALL & ~Xr):
            stack.append((K, Xr, H))
        if stats['nodes'] % 500 == 0:
            print(json.dumps({'nodes': stats['nodes'], 'stack': len(stack), 'sdp': stats['sdp'], 'fast': stats['fast'],
                              'forced': stats['forced'], 'best': best, 'leaves_over_tau': len(leaves_over),
                              'status': stats['status'], 'min_margin': stats['min_margin'], 't': round(time.time() - t0, 1)}), flush=True)
    res = {'mode': mode, 'tau': tau, 'mu_total': float(mu.sum()), 'support': int(len(Q)), 'complete': not timed_out,
           'best_leaf': best, 'n_leaves_over_tau': len(leaves_over), 'leaves_over_tau': leaves_over[:200], 'stats': stats,
           'n_nomeet_sets': len(nomeet_list), 'time': round(time.time() - t0, 1),
           'implied_uniform_lower_bound': (float(mu.sum()) / tau) if (not timed_out and not leaves_over) else None}
    json.dump(res, open(out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != 'leaves_over_tau'}), flush=True)


if __name__ == '__main__':
    main()
