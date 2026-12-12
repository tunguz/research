#!/usr/bin/env python3
"""C6 coverage check 3: independent re-verification of the pairwise-incompatible
word sets behind the lowest-margin bounds at points of W.

Own code (does not import the track's Cone / check_indep): rays from the
track's cfg JSON; for a pair of words (w, s) the pair cone
    K(w,s) = cone{p p^dag : p = conj(a x b), a in w, b in s, a not parallel b}
             + sum_{a shared by w and s} PSD(a^perp)
(every rank-one term of a Bob outcome that excludes both words lies in it).
Distance certificate: maximise -tr(Z G) over Z in K* with ||Z||_F <= 1 (SCS);
then repair Z' = Z + delta*I with delta = worst violation of the K* constraints
(p^dag Z p >= 0, U^dag Z U PSD), and report d = -tr(Z' G)/||Z'||_F.  d > 0
certifies G not in K(w,s) (up to float evaluation of the checks, ~1e-14).
Also solves the primal distance min ||G - X||_F, X in K (Clarabel) as a
cross-check.  Label: numerical with explicit margins.

Usage: pair_recheck.py [--procs 2]
Writes pair_recheck.json; --xval also compares verdicts with the track's Cone
code on random pairs (positive control for this checker).
"""
import itertools
import json
import os
import sys
import time
import warnings

import numpy as np

warnings.filterwarnings('ignore')
FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
OUT = os.path.dirname(os.path.abspath(__file__))


def load_specs():
    specs = {}
    for f in ('cfg_mubF6.json', 'cfg_mubF12_s3.json'):
        for c in json.load(open(os.path.join(FAM, 'data', f))):
            specs[c['name']] = c['alice']
    return specs


def bases_of(spec):
    out = []
    for B in spec:
        R = [np.array([complex(*z) for z in v]) for v in B]
        out.append([r / np.linalg.norm(r) for r in R])
    return out


def pair_generators(rw, rs):
    lines, planes = [], []
    for a in rw:
        for b in rs:
            if abs(abs(np.vdot(a, b)) - 1) < 1e-9:
                # shared ray: plane a^perp, orthonormal basis via QR
                M = np.column_stack([a, np.eye(3)[:, 0], np.eye(3)[:, 1], np.eye(3)[:, 2]])
                Q, _ = np.linalg.qr(M)
                U = Q[:, 1:3]
                # make sure U is orthogonal to a
                U = U - np.outer(a, a.conj() @ U)
                U, _ = np.linalg.qr(U)
                planes.append(U)
            else:
                p = np.conj(np.cross(a, b))
                lines.append(p / np.linalg.norm(p))
    return lines, planes


def dual_distance(G, lines, planes):
    import cvxpy as cp
    Z = cp.Variable((3, 3), hermitian=True)
    cons = [cp.norm(Z, 'fro') <= 1]
    for p in lines:
        cons.append(cp.real(p.conj() @ Z @ p) >= 0)
    for U in planes:
        cons.append(U.conj().T @ Z @ U >> 0)
    prob = cp.Problem(cp.Maximize(-cp.real(cp.trace(Z @ G))), cons)
    try:
        prob.solve(solver=cp.SCS, eps=1e-9, max_iters=200000)
    except Exception:  # noqa: BLE001
        return None, 'scs_error'
    if Z.value is None:
        return None, prob.status
    Zv = (Z.value + Z.value.conj().T) / 2
    viol = 0.0
    for p in lines:
        viol = max(viol, -float(np.real(p.conj() @ Zv @ p)))
    for U in planes:
        viol = max(viol, -float(np.linalg.eigvalsh(U.conj().T @ Zv @ U).min()))
    Zr = Zv + viol * np.eye(3)
    # re-check repaired certificate explicitly
    ok_lines = all(float(np.real(p.conj() @ Zr @ p)) >= -1e-13 for p in lines)
    ok_planes = all(float(np.linalg.eigvalsh(U.conj().T @ Zr @ U).min()) >= -1e-13 for U in planes)
    d = -float(np.real(np.trace(Zr @ G))) / float(np.linalg.norm(Zr))
    return {'d_cert': d, 'repair_delta': viol, 'ok_lines': ok_lines, 'ok_planes': ok_planes,
            'scs_value': float(prob.value)}, prob.status


def primal_distance(G, lines, planes):
    import cvxpy as cp
    c = cp.Variable(len(lines), nonneg=True) if lines else None
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in planes]
    expr = 0
    if lines:
        expr = expr + sum(c[q] * np.outer(p, p.conj()) for q, p in enumerate(lines))
    for X, U in zip(Xs, planes):
        expr = expr + U @ X @ U.conj().T
    prob = cp.Problem(cp.Minimize(cp.norm(G - expr, 'fro')), [X >> 0 for X in Xs])
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:  # noqa: BLE001
        return None
    return float(prob.value) if prob.value is not None else None


def check_set(job):
    os.environ['OMP_NUM_THREADS'] = '1'
    name, point, G, S, src, target = job
    specs = load_specs()
    bases = bases_of(specs[name])
    words = list(itertools.product(*[range(3) for _ in bases]))
    G = np.asarray(G)
    G = (G + G.conj().T) / 2
    G = G / np.trace(G).real
    res = []
    t0 = time.time()
    for i, j in itertools.combinations(S, 2):
        rw = [bases[x][o] for x, o in enumerate(words[i])]
        rs = [bases[x][o] for x, o in enumerate(words[j])]
        lines, planes = pair_generators(rw, rs)
        span = [*lines] + [v for U in planes for v in U.T]
        rank = np.linalg.matrix_rank(np.array(span), tol=1e-9) if span else 0
        if rank < 3:
            res.append({'pair': [i, j], 'verdict': 'incompatible (generators do not span C^3)', 'd_cert': None,
                        'd_primal': None, 'nlines': len(lines), 'nplanes': len(planes)})
            continue
        info, st = dual_distance(G, lines, planes)
        dp = primal_distance(G, lines, planes)
        rec = {'pair': [i, j], 'nlines': len(lines), 'nplanes': len(planes), 'scs_status': st, 'd_primal': dp}
        if info:
            rec.update(info)
            good = info['d_cert'] > 1e-7 and info['ok_lines'] and info['ok_planes']
        else:
            good = False
        rec['verdict'] = 'incompatible (certified)' if good else 'NOT certified'
        res.append(rec)
    ncert = sum(1 for r in res if r['verdict'].startswith('incompatible'))
    dmin = min([r['d_cert'] for r in res if r.get('d_cert') is not None] or [None]) if res else None
    out = {'name': name, 'point': point, 'src': src, 'target': target, 'size': len(S),
           'pairs': len(res), 'pairs_certified': ncert, 'min_d_cert': dmin,
           'min_d_primal': min([r['d_primal'] for r in res if r.get('d_primal') is not None] or [None]),
           'failed': [r for r in res if not r['verdict'].startswith('incompatible')],
           'time': round(time.time() - t0, 1)}
    return out


def xval_job(job):
    """Positive control for this checker: random pairs at a point, verdict of the
    track's Cone code (lib/povm_check.Cone) vs this checker's distance."""
    os.environ['OMP_NUM_THREADS'] = '1'
    name, point, G, npairs, seed = job
    sys.path.insert(0, os.path.join(FAM, 'lib'))
    import fam_common as FC  # noqa: E402
    import run_eval as RE  # noqa: E402
    import povm_check as PC  # noqa: E402
    specs = load_specs()
    al = FC.distinct_bases(RE.to_alice(specs[name]))
    C = FC.Config(al)
    G = np.asarray(G)
    G = (G + G.conj().T) / 2
    G1 = G / np.trace(G).real
    cone = PC.Cone(C, 3 * G1)
    nb = len(C.words)
    el = [0] * nb
    for g, mk in enumerate(cone.masks):
        x = mk
        while x:
            low = x & -x
            el[low.bit_length() - 1] |= 1 << g
            x ^= low
    bases = bases_of(specs[name])
    words = list(itertools.product(*[range(3) for _ in bases]))
    assert words == list(C.words)
    rng = np.random.default_rng(seed)
    rows = []
    for _ in range(npairs):
        i, j = [int(x) for x in rng.choice(nb, 2, replace=False)]
        E = el[i] & el[j]
        track_feasible = bool(E) and cone.feasible(E)
        rw = [bases[x][o] for x, o in enumerate(words[i])]
        rs = [bases[x][o] for x, o in enumerate(words[j])]
        lines, planes = pair_generators(rw, rs)
        span = [*lines] + [v for U in planes for v in U.T]
        rank = np.linalg.matrix_rank(np.array(span), tol=1e-9) if span else 0
        if rank < 3:
            d = float('inf')
        else:
            d = primal_distance(G1, lines, planes)
        mine_feasible = d is not None and d < 1e-6
        rows.append({'pair': [i, j], 'track_feasible': track_feasible, 'd_primal': d, 'mine_feasible': mine_feasible})
    agree = sum(1 for r in rows if r['track_feasible'] == r['mine_feasible'])
    return {'name': name, 'point': point, 'npairs': len(rows), 'agree': agree,
            'n_track_feasible': sum(r['track_feasible'] for r in rows),
            'n_mine_feasible': sum(r['mine_feasible'] for r in rows),
            'disagreements': [r for r in rows if r['track_feasible'] != r['mine_feasible']],
            'min_d_infeasible': min([r['d_primal'] for r in rows if not r['mine_feasible'] and r['d_primal'] not in (None, float('inf'))] or [None])}


def main():
    procs = 2
    if '--procs' in sys.argv:
        procs = int(sys.argv[sys.argv.index('--procs') + 1])
    recs = []
    for fn in ('points2.jsonl', 'points2b.jsonl', 'points2_near.jsonl', 'points2_near_b.jsonl'):
        for line in open(os.path.join(FAM, 'data', fn)):
            r = json.loads(line)
            r['src'] = fn
            recs.append(r)
    best = {}
    for r in recs:
        k = (r['name'], r['point'])
        if k not in best or r['indep_lb'] > best[k]['indep_lb']:
            best[k] = r
    low = [r for r in best.values() if r['t'] > 0 and r['indep_lb'] <= r['target'] + 3]
    low.sort(key=lambda r: (r['indep_lb'] - r['target'], r['name']))
    jobs = []
    for r in low:
        G = np.array([[complex(*z) for z in row] for row in r['G']])
        jobs.append((r['name'], r['point'], G, r['indep_set'], r['src'], r['target']))
    # flagged point: the 9-word set of flag_indep (s7)
    fl = json.load(open(os.path.join(FAM, 'data', 'flag_indep_mubF6_s6_000-001-002-004-010-011_D210_t0.10_s7.json')))
    rr = best[(fl['name'], fl['point'])]
    G = np.array([[complex(*z) for z in row] for row in rr['G']])
    jobs.append((fl['name'], fl['point'] + ' [flag_indep 9-set]', G, fl['indep_set'], 'flag_indep_s7', rr['target']))
    import multiprocessing as mp
    ctx = mp.get_context('spawn')
    out = {'pairsets': [], 'xval': []}
    t0 = time.time()
    with ctx.Pool(procs) as P:
        for res in P.imap_unordered(check_set, jobs):
            out['pairsets'].append(res)
            print('%.0fs %s %s size=%d certified %d/%d min_d_cert=%s min_d_primal=%s' % (
                time.time() - t0, res['name'], res['point'], res['size'], res['pairs_certified'], res['pairs'],
                res['min_d_cert'], res['min_d_primal']), flush=True)
            json.dump(out, open(os.path.join(OUT, 'pair_recheck.json'), 'w'), indent=1)
        if '--xval' in sys.argv:
            xjobs = []
            for k, (nm, pt) in enumerate([('mubF6_s6:000|001|002|010|011|015', 'D210_t0.20'),
                                          ('mubF6_s6:000|001|002|004|010|013', 'D150_t0.10'),
                                          ('mubF6_s6:000|001|002|004|010|011', 'D210_t0.10'),
                                          ('mubF6_s5:000|001|002|004|010', 'offdiag_3+1_t0.35')]):
                r = best.get((nm, pt))
                if r is None:
                    continue
                G = np.array([[complex(*z) for z in row] for row in r['G']])
                xjobs.append((nm, pt, G, 60, 100 + k))
            for res in P.imap_unordered(xval_job, xjobs):
                out['xval'].append(res)
                print('xval %s %s agree %d/%d track_feasible=%d mine_feasible=%d min_d_infeasible=%s' % (
                    res['name'], res['point'], res['agree'], res['npairs'], res['n_track_feasible'],
                    res['n_mine_feasible'], res['min_d_infeasible']), flush=True)
                json.dump(out, open(os.path.join(OUT, 'pair_recheck.json'), 'w'), indent=1)
    print('done %.0fs' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    os.environ.setdefault('OMP_NUM_THREADS', '1')
    os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
    os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
    main()
