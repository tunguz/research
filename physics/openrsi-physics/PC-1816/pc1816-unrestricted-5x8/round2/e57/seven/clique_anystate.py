#!/usr/bin/env python3
"""Do the exact G = I cliques persist over all admissible states?

For a configuration alive at I with a 7-clique of pairwise incompatible
words (clique_lb.py), and each pair (w1, w2) of the clique, compute
    d = min { ||G - X||_F : G in W_S, tr G = 1, X in C(w1, w2) }
where C(w1, w2) = cone{ v v^dag : v = perp(a1, a2), a1 in w1, a2 in w2 }
                + sum{ PSD(a^perp) : a shared by w1 and w2 }   (trace-1 G here)
and W_S = {G : G in K_w for w in S} is the relaxation of W by a word set S
grown by cutting planes (a minimiser G* is tested against all words; violated
words are added).  d > D_TOL on W_S implies the pair is incompatible at every
G in W (W is contained in W_S).  If every pair has d > D_TOL, then at every
state whose Alice marginal lies in W the 7 words stay pairwise incompatible,
so >= 7 Bob settings are needed at every state (states outside W admit no
game at all).  If some pair reaches d ~ 0 at a point G* that violates no
word, the clique fails at that admissible state (inconclusive).
Numerical (Clarabel SOC; single-word tests via wordsdp).
Usage: clique_anystate.py CLIQUES.jsonl[,CLIQUES2.jsonl] OUT.jsonl [procs]"""
import itertools
import json
import os
import random
import sys
import time
from multiprocessing import Pool

import numpy as np

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
D_TOL = 1e-6


def pair_gens(T, bases, w1, w2):
    lines, planes = [], []
    r1 = [bases[x][o] for x, o in enumerate(w1)]
    r2 = [bases[x][o] for x, o in enumerate(w2)]
    for a in r1:
        for b in r2:
            va, vb = T.rays[a], T.rays[b]
            c = np.conj(np.cross(va, vb))
            n = np.linalg.norm(c)
            if n < 1e-9:
                if a not in planes:
                    planes.append(a)
            else:
                lines.append(c / n)
    return lines, planes


def min_dist(Wsv, S, lines, planes):
    """min ||G - X||_F over G in W_S (tr G = 1), X in C(pair)."""
    import clarabel
    from scipy import sparse
    import wset7
    WS = Wsv.WS
    blocks = [Wsv.word_rays(w) for w in S]
    nL, nP = len(lines), len(planes)
    # variables: g(9) | y blocks for words | c (nL) | x (4 nP) | t
    nY = sum(4 * len(b) for b in blocks)
    oc = 9 + nY
    ox = oc + nL
    ot = ox + 4 * nP
    nvar = ot + 1
    eq, soc, nonneg = [], [], []
    off = 9
    for b in blocks:
        A = np.zeros((9, nvar)); A[:, :9] = -np.eye(9)
        for r in b:
            A[:, off:off + 4] = Wsv.pm[r]
            S4 = np.zeros((4, nvar))
            S4[0, off] = -1; S4[0, off + 1] = -1; S4[1, off] = -1; S4[1, off + 1] = 1
            S4[2, off + 2] = -2; S4[3, off + 3] = -2
            soc.append(S4)
            off += 4
        eq.append(A)
    tr = np.zeros((1, nvar)); tr[0, :3] = 1
    eq.append(tr)
    # distance SOC: (t, Phi(g) - Phi(X)) in SOC(10), Phi = scaled Frobenius coordinates
    scale = np.array([1, 1, 1] + [np.sqrt(2)] * 6)       # coords(M) -> Frobenius coordinates
    D = np.zeros((10, nvar)); D[0, ot] = -1
    D[1:, :9] = -np.diag(scale)
    for q, v in enumerate(lines):
        D[1:, oc + q] = scale * wset7.coords(np.outer(v, v.conj()))
    for q, a in enumerate(planes):
        D[1:, ox + 4 * q: ox + 4 * q + 4] = scale[:, None] * Wsv.pm[a]
        S4 = np.zeros((4, nvar)); o = ox + 4 * q
        S4[0, o] = -1; S4[0, o + 1] = -1; S4[1, o] = -1; S4[1, o + 1] = 1; S4[2, o + 2] = -2; S4[3, o + 3] = -2
        soc.append(S4)
    if nL:
        N = np.zeros((nL, nvar)); N[np.arange(nL), oc + np.arange(nL)] = -1
        nonneg.append(N)
    Aeq = np.vstack(eq)
    beq = np.zeros(Aeq.shape[0]); beq[-1] = 1
    mats = [Aeq] + ([np.vstack(nonneg)] if nonneg else []) + [D] + soc
    A = sparse.csc_matrix(np.vstack(mats))
    b = np.concatenate([beq] + ([np.zeros(nL)] if nL else []) + [np.zeros(10)] + [np.zeros(4 * len(soc))])
    cones = [clarabel.ZeroConeT(Aeq.shape[0])] + ([clarabel.NonnegativeConeT(nL)] if nL else []) + \
            [clarabel.SecondOrderConeT(10)] + [clarabel.SecondOrderConeT(4) for _ in soc]
    c = np.zeros(nvar); c[ot] = 1
    s = clarabel.DefaultSettings(); s.verbose = False
    sol = clarabel.DefaultSolver(sparse.csc_matrix((nvar, nvar)), c, A, b, cones, s).solve()
    G = WS.h_to_mat(np.array(sol.x[:9]))
    return float(sol.obj_val), G, str(sol.status)


def job(arg):
    import warnings
    warnings.filterwarnings('ignore')
    lib, idx, clique = arg
    import wset7
    t0 = time.time()
    rec = {'lib': lib, 'idx': list(idx), 'clique': clique, 'pairs': []}
    try:
        Wsv = wset7.Wsolver(lib, idx)
        rng = random.Random(3)
        S = set(tuple(w) for w in clique)
        for _ in range(10):
            S.add(tuple(rng.randrange(3) for _ in range(Wsv.m)))
        allok = True
        for w1, w2 in itertools.combinations([tuple(w) for w in clique], 2):
            lines, planes = pair_gens(Wsv.T, Wsv.bases, w1, w2)
            hist = []
            verdict = None
            for rnd in range(40):
                d, G, st = min_dist(Wsv, sorted(S), lines, planes)
                if d > D_TOL and st in ('Solved', 'AlmostSolved'):
                    verdict = 'incompatible-on-W'
                    hist.append([rnd, d, st, len(S)])
                    break
                viol, nviol, _ = Wsv.violated(G)
                hist.append([rnd, d, st, len(S), nviol])
                if nviol == 0:
                    verdict = 'compatible-at-admissible-G'
                    rec.setdefault('compatible_points', []).append(
                        {'pair': [list(w1), list(w2)], 'd': d,
                         'G': [[[float(z.real), float(z.imag)] for z in row] for row in G],
                         'eig': np.sort(np.linalg.eigvalsh(G))[::-1].tolist()})
                    break
                for v, w in viol:
                    S.add(w)
            if verdict is None:
                verdict = 'undecided'
            if verdict != 'incompatible-on-W':
                allok = False
            rec['pairs'].append({'pair': [list(w1), list(w2)], 'verdict': verdict, 'rounds': len(hist),
                                 'final': hist[-1]})
            if verdict == 'compatible-at-admissible-G':
                break          # this clique fails somewhere in W; stop early
        rec['clique_persists_on_W'] = allok
        rec['n_cut_words'] = len(S)
        rec['min_d'] = min(p['final'][1] for p in rec['pairs'])
        rec['err'] = None
    except Exception:
        import traceback
        rec['err'] = traceback.format_exc()[-800:]
    rec['time'] = time.time() - t0
    return rec


def main():
    srcs, out = sys.argv[1].split(','), sys.argv[2]
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    only = None
    if len(sys.argv) > 4:
        only = {tuple(x[1]) for x in json.load(open(sys.argv[4]))}
    cl = {}
    for s in srcs:
        for l in open(s):
            r = json.loads(l)
            if r.get('all_pairs_certified') and (r.get('k_exact') or 0) >= 7:
                cl[(r['lib'], tuple(r['idx']))] = r['clique_numeric']
    jobs = [(l, i, c) for (l, i), c in cl.items() if only is None or i in only]
    done = set()
    if os.path.exists(out):
        for line in open(out):
            r = json.loads(line)
            if not r.get('err'):
                done.add((r['lib'], tuple(r['idx'])))
    todo = [j for j in jobs if (j[0], tuple(j[1])) not in done]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(out, 'a') as f, Pool(procs, maxtasksperchild=10) as P:
        for n, r in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'], 'persists', r.get('clique_persists_on_W'),
                  'min_d', r.get('min_d'), 'cuts', r.get('n_cut_words'), '%.0fs' % r['time'],
                  (r.get('err') or '')[:300], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
