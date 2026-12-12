#!/usr/bin/env python3
"""EXACT any-state certificates for configurations whose G = I clique stays
pairwise incompatible over the whole admissible set W (clique_anystate.py).

For a pair (w1, w2) of clique words, let C = C(w1, w2) (cone of the common
perpendiculars v = perp(a1, a2) and of PSD(a^perp) for shared rays) and
K_w = sum_x PSD(a_{x,w_x}^perp).  Farkas-type certificate:
    H_0 with v^dag H_0 v >= 0 (all v), H_0 >= 0 on shared planes,
    H_w (w in S') with H_w >= 0 on every plane a^perp, a in w,
    H_0 + sum_w H_w  negative definite.
Then no nonzero G lies in C and in every K_w (w in S'): for such G,
<H_0, G> >= 0 and <H_w, G> >= 0, while <H_0 + sum H_w, G> < 0.  Since every
admissible marginal G (in W) lies in every K_w, the pair is incompatible at
EVERY admissible state; with all 21 pairs certified, >= 7 Bob settings are
needed at every state whose marginal is in W, and states outside W admit no
game.  So the 7 Alice bases admit no 7x6 game at any state.
Numerics: cutting planes (clique_anystate.min_dist) give the word set S;
the certificate SDP (Clarabel, direct conic form) maximises t with the sum
<= -t I; each H is shifted by DELTA*I and rounded to Q(w) (denominator DEN),
then everything is verified in exact arithmetic here (an independent check
is verify_anystate.py).
Usage: anystate_certs.py OUT.jsonl [procs] [CLIQUE_SOURCE.jsonl]"""
import itertools
import json
import os
import random
import sys
import time
from fractions import Fraction as F
from multiprocessing import Pool

import numpy as np

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, 'attack', 'povm', 'survivors'))
DEN = 10 ** 9
DELTA = F(1, 10 ** 6)


def svec_maps():
    """21x9 matrix: svec(Emb(H)) for H = sum h_j EB_j (Clarabel PSDTriangleConeT(6) convention)."""
    import wordsdp as WS
    cols = []
    for E in WS.EB:
        A, B = E.real, E.imag
        M = np.block([[A, -B], [B, A]])
        s = []
        for j in range(6):
            for i in range(j + 1):
                s.append(M[i, j] * (np.sqrt(2) if i < j else 1.0))
        cols.append(s)
    sI = []
    for j in range(6):
        for i in range(j + 1):
            sI.append(1.0 if i == j else 0.0)
    return np.array(cols).T, np.array(sI)


def soc_rows_for(U):
    import wordsdp as WS
    return WS.soc_rows(U)            # 4x9: (p+q, p-q, 2Re z, 2Im z) of U^dag H U


def cert_sdp(lines, plane_Us0, word_planes):
    """Variables: h0 (9), h_w (9 each), t.  maximise t."""
    import clarabel
    from scipy import sparse
    nW = len(word_planes)
    n = 9 * (1 + nW) + 1
    it = n - 1
    rows, bs, cones = [], [], []
    # box -1 <= coords <= 1 (all H)
    Ab = np.zeros((2 * (n - 1), n))
    Ab[:n - 1, :n - 1] = np.eye(n - 1); Ab[n - 1:, :n - 1] = -np.eye(n - 1)
    rows.append(Ab); bs.append(np.ones(2 * (n - 1))); cones.append(clarabel.NonnegativeConeT(2 * (n - 1)))
    # lines: v^dag H0 v >= 0  ->  s = (v-row) . h0 >= 0
    import wordsdp as WS
    if lines:
        Al = np.zeros((len(lines), n))
        for q, v in enumerate(lines):
            Al[q, :9] = -np.array([np.real(v.conj() @ E @ v) for E in WS.EB])
        rows.append(Al); bs.append(np.zeros(len(lines))); cones.append(clarabel.NonnegativeConeT(len(lines)))
    # shared planes for H0, and planes of each word for H_w: SOC(4)
    def add_soc(L, off):
        A = np.zeros((4, n)); A[:, off:off + 9] = -L
        rows.append(A); bs.append(np.zeros(4)); cones.append(clarabel.SecondOrderConeT(4))
    for U in plane_Us0:
        add_soc(soc_rows_for(U), 0)
    for k, Us in enumerate(word_planes):
        for U in Us:
            add_soc(soc_rows_for(U), 9 * (1 + k))
    # sum + t I <= 0 :  s = svec(-Emb(sum) - t I6) in PSD
    SV, sI = svec_maps()
    Ap = np.zeros((21, n))
    for k in range(1 + nW):
        Ap[:, 9 * k: 9 * k + 9] = SV
    Ap[:, it] = sI
    rows.append(Ap); bs.append(np.zeros(21)); cones.append(clarabel.PSDTriangleConeT(6))
    A = sparse.csc_matrix(np.vstack(rows))
    b = np.concatenate(bs)
    c = np.zeros(n); c[it] = -1.0
    s = clarabel.DefaultSettings(); s.verbose = False
    sol = clarabel.DefaultSolver(sparse.csc_matrix((n, n)), c, A, b, cones, s).solve()
    x = np.array(sol.x)
    return -float(sol.obj_val), [x[9 * k: 9 * k + 9] for k in range(1 + nW)], str(sol.status)


def exact_check(M, Hs_e, lines_e, shared_e, word_rays_e):
    """Hs_e[0] = H0, Hs_e[1:] = H_w (exact, Q(w) pairs).  Returns (ok, why)."""
    Z = (F(0), F(0))
    form = M.herm_form

    def psd_on_plane(H, a):
        b1, b2 = M.perp_basis(a)
        m11 = form(H, b1, b1); m22 = form(H, b2, b2); m12 = form(H, b1, b2)
        if m11[1] != 0 or m22[1] != 0:
            return False
        return m11[0] >= 0 and m22[0] >= 0 and m11[0] * m22[0] - M.nrm(m12) >= 0
    H0 = Hs_e[0]
    for v in lines_e:
        q = form(H0, v, v)
        if q[1] != 0 or q[0] < 0:
            return False, 'H0 negative on a line'
    for a in shared_e:
        if not psd_on_plane(H0, a):
            return False, 'H0 not PSD on shared plane'
    for H, rays in zip(Hs_e[1:], word_rays_e):
        for a in rays:
            if not psd_on_plane(H, a):
                return False, 'H_w not PSD on a plane'
    S = [[Z] * 3 for _ in range(3)]
    for H in Hs_e:
        for i in range(3):
            for j in range(3):
                S[i][j] = M.add(S[i][j], H[i][j])
    N = [[M.sub(Z, S[i][j]) for j in range(3)] for i in range(3)]       # -sum
    d1 = N[0][0]
    d2 = M.sub(M.mul(N[0][0], N[1][1]), M.mul(N[0][1], N[1][0]))
    d3 = M.add(M.sub(M.mul(N[0][0], M.sub(M.mul(N[1][1], N[2][2]), M.mul(N[1][2], N[2][1]))),
                     M.mul(N[0][1], M.sub(M.mul(N[1][0], N[2][2]), M.mul(N[1][2], N[2][0])))),
               M.mul(N[0][2], M.sub(M.mul(N[1][0], N[2][1]), M.mul(N[1][1], N[2][0]))))
    for d in (d1, d2, d3):
        if d[1] != 0 or not d[0] > 0:
            return False, 'sum not negative definite'
    return True, None


def to_exact(h, M):
    """9 real coords -> exact Q(w) Hermitian matrix, after adding DELTA*I."""
    import wordsdp as WS
    H = WS.h_to_mat(h)
    def rat(z):
        q = F(round(z.imag / (np.sqrt(3) / 2) * DEN), DEN)
        p = F(round((z.real + float(q) / 2) * DEN), DEN)
        return (p, q)
    He = [[None] * 3 for _ in range(3)]
    for i in range(3):
        He[i][i] = (F(round(H[i, i].real * DEN), DEN) + DELTA, F(0))
        for j in range(i + 1, 3):
            He[i][j] = rat(H[i, j])
            He[j][i] = M.conj(He[i][j])
    return He


def job(arg):
    import warnings
    warnings.filterwarnings('ignore')
    lib, idx, clique = arg
    import wset7
    import wordsdp as WS
    import clique_anystate as CA
    import library_sweep as LS
    import exact_dead_words as M
    t0 = time.time()
    rec = {'lib': lib, 'idx': list(idx), 'clique': clique, 'pairs': []}
    try:
        Wsv = wset7.Wsolver(lib, idx)
        LS.init(lib)
        ER = [M.exact_ray(v) for v in LS.RAYS]
        bases = Wsv.bases
        rng = random.Random(3)
        S = set(tuple(w) for w in clique)
        for _ in range(10):
            S.add(tuple(rng.randrange(3) for _ in range(Wsv.m)))
        allok = True
        for w1, w2 in itertools.combinations([tuple(w) for w in clique], 2):
            lines, planes = CA.pair_gens(Wsv.T, bases, w1, w2)
            d = None
            for rnd in range(40):
                d, G, st = CA.min_dist(Wsv, sorted(S), lines, planes)
                if d > CA.D_TOL and st in ('Solved', 'AlmostSolved'):
                    break
                viol, nviol, _ = Wsv.violated(G)
                if nviol == 0:
                    break
                for v, w in viol:
                    S.add(w)
            pr = {'pair': [list(w1), list(w2)], 'd': d}
            if d is None or d <= CA.D_TOL:
                pr['certificate'] = None
                pr['why'] = 'pair not separated from W_S'
                rec['pairs'].append(pr); allok = False
                continue
            Ws = sorted(S)
            word_planes = [[WS.plane_basis(Wsv.T.rays[r]) for r in Wsv.word_rays(w)] for w in Ws]
            plane_U0 = [WS.plane_basis(Wsv.T.rays[a]) for a in planes]
            t, hs, st = cert_sdp(lines, plane_U0, word_planes)
            pr['t'] = t; pr['sdp_status'] = st
            # exact rounding (drop negligible H_w)
            r1 = [bases[x][o] for x, o in enumerate(w1)]
            r2 = [bases[x][o] for x, o in enumerate(w2)]
            lines_e, shared_e = [], []
            for a in r1:
                for b in r2:
                    ae = tuple((F(u[0]), F(u[1])) for u in ER[a])
                    be = tuple((F(u[0]), F(u[1])) for u in ER[b])
                    cr = M.cross(ae, be)
                    if all(u == (0, 0) for u in cr):
                        if ae not in shared_e:
                            shared_e.append(ae)
                    else:
                        lines_e.append(tuple(M.conj(u) for u in cr))
            keep = [k for k in range(len(Ws)) if np.max(np.abs(hs[1 + k])) > 1e-9]
            Hs_e = [to_exact(hs[0], M)] + [to_exact(hs[1 + k], M) for k in keep]
            wr_e = [[tuple((F(u[0]), F(u[1])) for u in ER[r]) for r in Wsv.word_rays(Ws[k])] for k in keep]
            ok, why = (False, 'sdp margin too small') if t < 1e-4 else exact_check(M, Hs_e, lines_e, shared_e, wr_e)
            pr['exact_ok'] = ok
            pr['why'] = why
            if ok:
                ser = lambda H: [[[str(H[i][j][0]), str(H[i][j][1])] for j in range(3)] for i in range(3)]
                pr['certificate'] = {'H0': ser(Hs_e[0]),
                                     'words': [[list(Ws[k]), ser(H)] for k, H in zip(keep, Hs_e[1:])]}
            else:
                pr['certificate'] = None
                allok = False
            rec['pairs'].append(pr)
        rec['all_pairs_certified'] = allok
        rec['n_cut_words'] = len(S)
        rec['err'] = None
    except Exception:
        import traceback
        rec['err'] = traceback.format_exc()[-800:]
    rec['time'] = time.time() - t0
    return rec


def main():
    out = sys.argv[1]
    procs = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    cl = {}
    for fn in ('clique7.jsonl', 'clique7_retry.jsonl'):
        for l in open(os.path.join(HERE, 'results', fn)):
            r = json.loads(l)
            if r.get('all_pairs_certified') and (r.get('k_exact') or 0) >= 7:
                cl[(r['lib'], tuple(r['idx']))] = r['clique_numeric']
    pers = [json.loads(l) for l in open(os.path.join(HERE, 'results', 'clique_anystate.jsonl'))]
    jobs = [(r['lib'], tuple(r['idx']), cl[(r['lib'], tuple(r['idx']))]) for r in pers if r.get('clique_persists_on_W')]
    if len(sys.argv) > 3:
        # alternative source: records with 'clique_on_W' of size >= 7 (clique_anystate3/4.py)
        jobs = []
        for l in open(sys.argv[3]):
            r = json.loads(l)
            if not r.get('err') and (r.get('k_on_W') or 0) >= 7:
                jobs.append((r['lib'], tuple(r['idx']), r['clique_on_W'][:7]))
    done = set()
    if os.path.exists(out):
        for line in open(out):
            r = json.loads(line)
            if not r.get('err'):
                done.add((r['lib'], tuple(r['idx'])))
    todo = [j for j in jobs if (j[0], j[1]) not in done]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(out, 'a') as f, Pool(procs, maxtasksperchild=4) as P:
        for n, r in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(r) + '\n'); f.flush()
            ts = [round(p.get('t', -1), 5) for p in r.get('pairs', [])]
            print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'], 'all_certified', r.get('all_pairs_certified'),
                  'min_t', min(ts) if ts else None, 'fails', [p.get('why') for p in r.get('pairs', []) if not p.get('exact_ok')][:3],
                  '%.0fs' % r['time'], (r.get('err') or '')[:400], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
