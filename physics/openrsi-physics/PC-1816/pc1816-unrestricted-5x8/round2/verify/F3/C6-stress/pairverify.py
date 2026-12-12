#!/usr/bin/env python3
"""Independent re-verification (skeptic C6-stress) of the pairwise-incompatible
word sets that track F3 uses as lower bounds at tested points G of W.

Independent of F3's code: the Alice rays are rebuilt from the orbit NAME
(standard basis + diag(z^e) F, z = exp(2 pi i/N)) and compared with F3's cfg
file only to fix the word indexing.  For a pair of words (w, s) the cone
    K(w,s) = cone{p p^dag : p = perp(a,b), a in w, b in s, a != b}
           + sum_{a shared by w and s} PSD(a^perp)
contains G iff one Bob setting can exclude both words at G.
Separation is searched by a cutting-plane LP (HiGHS, no SDP solver): Hermitian
Z (9 real parameters, entries boxed in [-1,1]), p^dag Z p >= 0 for all lines,
(U q)^dag Z (U q) >= 0 for sampled / separated q in each shared plane,
minimise tr(Z G).  The LP answer is then made rigorous up to float rounding:
Z' = Z + delta I with delta = max(0, -min line value, -min plane eigenvalue)
satisfies every dual constraint exactly; the pair is CERTIFIED incompatible iff
tr(Z' G) < -1e-9.  If the LP relaxation (fewer constraints than the true dual)
has optimum 0, no separator exists at all: the pair is jointly excludable at G
(this is then confirmed by a primal decomposition with cvxpy/Clarabel).
Label: numerical (floating point), but each certificate is checked directly.
"""
import itertools
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import linprog

F3 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
OUT = os.path.dirname(os.path.abspath(__file__))


def parse_name(name):
    fam, codes = name.split(':')
    N = int(fam[len('mubF'):fam.index('_')])
    es = []
    for c in codes.split('|'):
        assert len(c) == 3, c          # all larger-W orbits are N = 6 with 3-digit codes
        es.append(tuple(int(ch) for ch in c))
    return N, es


def build_from_name(name):
    N, es = parse_name(name)
    z = np.exp(2j * np.pi / N)
    w = np.exp(2j * np.pi / 3)
    F = np.array([[1, 1, 1], [1, w, w * w], [1, w * w, w]]) / np.sqrt(3)
    al = [[np.eye(3, dtype=complex)[k] for k in range(3)]]
    for e in es:
        M = np.diag([z ** x for x in e]) @ F
        al.append([M[:, j] for j in range(3)])
    return al


def load_cfg():
    specs = {}
    for f in ('cfg_mubF6.json', 'cfg_mubF12_s3.json'):
        for c in json.load(open(os.path.join(F3, 'data', f))):
            specs[c['name']] = [[np.array([complex(*zz) for zz in v]) for v in B] for B in c['alice']]
    return specs


def same_ray(a, b, tol=1e-9):
    return abs(abs(np.vdot(a, b)) / (np.linalg.norm(a) * np.linalg.norm(b)) - 1) < tol


def perp(a, b):
    c = np.conj(np.cross(a, b))
    return c / np.linalg.norm(c)


def plane_basis(a):
    _, _, vh = np.linalg.svd(a.conj()[None, :])
    return np.array([vh[1].conj(), vh[2].conj()]).T      # columns orthonormal, orthogonal to a


def herm_from_x(x):
    d1, d2, d3, r12, i12, r13, i13, r23, i23 = x
    return np.array([[d1, r12 + 1j * i12, r13 + 1j * i13],
                     [r12 - 1j * i12, d2, r23 + 1j * i23],
                     [r13 - 1j * i13, r23 - 1j * i23, d3]])


def lin_row(v):
    """coefficients c with v^dag Z v = c . x"""
    v = np.asarray(v)
    a = np.abs(v) ** 2
    # v^dag Z v = sum |v_i|^2 Z_ii + 2 Re(conj(v_i) Z_ij v_j) for i<j
    row = [a[0], a[1], a[2]]
    for (i, j) in ((0, 1), (0, 2), (1, 2)):
        t = np.conj(v[i]) * v[j]
        # 2 Re(t (r + i im)) = 2 (Re t) r - 2 (Im t) im
        row += [2 * t.real, -2 * t.imag]
    return np.array(row)


def tr_row(G):
    # tr(Z G) = sum_ij Z_ij G_ji
    row = [G[0, 0].real, G[1, 1].real, G[2, 2].real]
    for (i, j) in ((0, 1), (0, 2), (1, 2)):
        g = G[j, i]       # Z_ij G_ji + Z_ji G_ij = 2 Re(Z_ij G_ji)
        row += [2 * g.real, -2 * g.imag]
    return np.array(row)


def sphere_q(n=60):
    out = []
    k = np.arange(n) + 0.5
    th = np.arccos(1 - 2 * k / n)
    ph = np.pi * (1 + 5 ** 0.5) * k
    for t, p in zip(th, ph):
        out.append(np.array([np.cos(t / 2), np.exp(1j * p) * np.sin(t / 2)]))
    return out


QS = sphere_q(60)


def pair_cone(rw, rs):
    lines, shared = [], []
    for a in rw:
        for b in rs:
            if same_ray(a, b):
                shared.append(a)
            else:
                lines.append(perp(a, b))
    return lines, [plane_basis(a) for a in shared]


def separate(G, lines, planes, rounds=30):
    """Return (status, info).  status: 'certified' | 'excludable' | 'unclear'."""
    c = tr_row(G)
    A = [-lin_row(p) for p in lines]
    cuts = []
    for U in planes:
        for q in QS:
            cuts.append(-lin_row(U @ q))
    best = None
    for rd in range(rounds):
        Aub = np.array(A + cuts) if (A or cuts) else None
        bub = np.zeros(len(A) + len(cuts)) if (A or cuts) else None
        res = linprog(c, A_ub=Aub, b_ub=bub, bounds=[(-1, 1)] * 9, method='highs')
        if res.status != 0:
            return 'unclear', {'lp_status': int(res.status)}
        Z = herm_from_x(res.x)
        lp_val = float(res.fun)
        if lp_val > -1e-10:
            return 'excludable', {'lp_val': lp_val}
        lv = [float(np.real(np.vdot(p, Z @ p))) for p in lines]
        pe = [float(np.linalg.eigvalsh(U.conj().T @ Z @ U)[0]) for U in planes]
        delta = max([0.0] + [-x for x in lv] + [-x for x in pe])
        trzg = float(np.real(np.trace(Z @ G)))
        val = trzg + delta * float(np.real(np.trace(G)))
        info = {'lp_val': lp_val, 'trZG': trzg, 'delta': delta, 'certified_trZpG': val,
                'min_line': min(lv) if lv else None, 'min_plane_eig': min(pe) if pe else None}
        if best is None or val < best['certified_trZpG']:
            best = info
        if val < -1e-9:
            # final rigorous recheck with the shifted Z'
            Zp = Z + delta * np.eye(3)
            ok_l = all(np.real(np.vdot(p, Zp @ p)) >= -1e-15 for p in lines)
            ok_p = all(np.linalg.eigvalsh(U.conj().T @ Zp @ U)[0] >= -1e-15 for U in planes)
            if ok_l and ok_p and np.real(np.trace(Zp @ G)) < -1e-9:
                info['Zp'] = [[[float(z.real), float(z.imag)] for z in row] for row in Zp]
                return 'certified', info
        # add separating cuts for planes with negative eigenvalue
        added = 0
        for U in planes:
            ev, V = np.linalg.eigh(U.conj().T @ Z @ U)
            if ev[0] < 0:
                cuts.append(-lin_row(U @ V[:, 0]))
                added += 1
        if not added:
            break
    return 'unclear', best


def primal_check(G, lines, planes):
    import cvxpy as cp
    c = cp.Variable(len(lines), nonneg=True) if lines else None
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in planes]
    expr = 0
    if lines:
        expr = expr + sum(c[k] * np.outer(p, p.conj()) for k, p in enumerate(lines))
    for X, U in zip(Xs, planes):
        expr = expr + U @ X @ U.conj().T
    r = cp.Variable()
    prob = cp.Problem(cp.Minimize(cp.norm(expr - G, 'fro')), [X >> 0 for X in Xs])
    prob.solve(solver=cp.CLARABEL)
    return prob.status, (None if prob.value is None else float(prob.value))


def check_record(args):
    rec, specs_alice, mine_alice = args
    G = np.array([[complex(*zz) for zz in row] for row in rec['G']])
    G = (G + G.conj().T) / 2
    G = 3 * G / np.trace(G).real
    al = specs_alice
    words = list(itertools.product(*[range(3) for _ in al]))
    S = rec['indep_set']
    out = {'name': rec['name'], 'point': rec['point'], 'src': rec['src'], 'size': len(S), 'T': rec['target'],
           'pairs': 0, 'certified': 0, 'excludable': [], 'unclear': [], 'worst_certified_margin': None}
    t0 = time.time()
    for i, j in itertools.combinations(S, 2):
        rw = [mine_alice[x][o] for x, o in enumerate(words[i])]
        rs = [mine_alice[x][o] for x, o in enumerate(words[j])]
        lines, planes = pair_cone(rw, rs)
        st, info = separate(G, lines, planes)
        out['pairs'] += 1
        if st == 'certified':
            out['certified'] += 1
            v = info['certified_trZpG']
            if out['worst_certified_margin'] is None or v > out['worst_certified_margin']:
                out['worst_certified_margin'] = v
        elif st == 'excludable':
            pst, pres = primal_check(G, lines, planes)
            out['excludable'].append([i, j, info, pst, pres])
        else:
            pst, pres = primal_check(G, lines, planes)
            out['unclear'].append([i, j, info, pst, pres])
    # certified clique bound: greedy removal of words in failed pairs (vertex cover)
    bad = [(p[0], p[1]) for p in out['excludable'] + out['unclear']]
    removed = set()
    for (i, j) in bad:
        if i not in removed and j not in removed:
            # remove the word that appears in more bad pairs
            ci = sum(1 for e in bad if i in e)
            cj = sum(1 for e in bad if j in e)
            removed.add(i if ci >= cj else j)
    out['certified_bound'] = len(S) - len(removed)
    out['margin_after'] = out['certified_bound'] - rec['target']
    out['time'] = round(time.time() - t0, 2)
    return out


def main():
    import multiprocessing as mp
    mode = sys.argv[1] if len(sys.argv) > 1 else 'tight'
    maxmargin = float(sys.argv[2]) if len(sys.argv) > 2 else 3
    specs = load_cfg()
    recs = []
    for fn in ('points2.jsonl', 'points2b.jsonl', 'points2_near.jsonl', 'points2_near_b.jsonl'):
        for l in open(os.path.join(F3, 'data', fn)):
            r = json.loads(l)
            r['src'] = fn
            recs.append(r)
    # one record per key: the one with the largest best_lb (as summarize.py does)
    best = {}
    for r in recs:
        k = (r['name'], r['point'], r['src'].startswith('points2_near'))
        if k not in best or (r.get('best_lb') or 0) > (best[k].get('best_lb') or 0):
            best[k] = r
    recs = [r for r in best.values() if r['point'] != 'I3' and r.get('indep_set')]
    # name-vs-cfg consistency of the rays (same bases, same column order, up to phase)
    names = sorted({r['name'] for r in recs})
    cons = {}
    for nm in names:
        mine = build_from_name(nm)
        theirs = specs[nm]
        ok = len(mine) == len(theirs) and all(same_ray(a, b) for A, B in zip(mine, theirs) for a, b in zip(A, B))
        cons[nm] = ok
    print('ray construction agrees with cfg for', sum(cons.values()), 'of', len(cons), 'orbits', flush=True)
    if mode == 'tight':
        sel = [r for r in recs if r['indep_lb'] - r['target'] <= maxmargin]
    elif mode == 'rest':
        sel = [r for r in recs if r['indep_lb'] - r['target'] > maxmargin]
    else:
        sel = recs
    sel.sort(key=lambda r: (r['indep_lb'] - r['target'], len(r['indep_set'])))
    print('records selected', len(sel), 'pairs', sum(len(r['indep_set']) * (len(r['indep_set']) - 1) // 2 for r in sel), flush=True)
    outfn = os.path.join(OUT, 'pairverify_%s_%g.jsonl' % (mode, maxmargin))
    done = set()
    if os.path.exists(outfn):
        for l in open(outfn):
            d = json.loads(l)
            done.add((d['name'], d['point'], d['src']))
    jobs = [(r, specs[r['name']], build_from_name(r['name'])) for r in sel if (r['name'], r['point'], r['src']) not in done]
    with mp.get_context('spawn').Pool(2) as pool, open(outfn, 'a') as fo:
        for o in pool.imap_unordered(check_record, jobs):
            fo.write(json.dumps(o) + '\n')
            fo.flush()
            print('%-36s %-22s size %2d T %d pairs %4d cert %4d excl %d unclear %d -> bound %d (margin %d) worst %.3g  %.1fs' % (
                o['name'], o['point'], o['size'], o['T'], o['pairs'], o['certified'], len(o['excludable']), len(o['unclear']),
                o['certified_bound'], o['margin_after'], o['worst_certified_margin'] if o['worst_certified_margin'] is not None else float('nan'), o['time']), flush=True)


if __name__ == '__main__':
    for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
        os.environ[k] = '1'
    main()
