#!/usr/bin/env python3
"""Step 3 of track N: configurations whose W is non-empty.

For each configuration (results/classify.jsonl, W != empty):
  * extent: support functions (16 Gell-Mann directions), max lambda_min,
    purity of the support maximizers (from classify.py);
  * active words: union of the dual supports of the 17 W-SOCPs; the
    relaxation W' (active words only) is an outer approximation of W;
  * fractional POVM covers (column generation, Farley bounds) at the
    centre (max-lambda_min point; I/3 when I/3 is in W), at every distinct
    support maximizer, and at 4 random convex combinations of them;
  * a ROBUST Farley bound valid at every G in W': weights mu from the
    centre's final restricted-master dual, U = upper bound on mu(T) over all
    word sets T feasible at SOME G in W' (best-first branch and bound), bound
    = sum(mu) / max(1, U)  (one pricing round, valid when stopped early).
Flags: any point cover <= T(m) = floor(44/m).
NUMERICAL.  Output results/wcover.jsonl.
Usage: wcover.py [--procs 2] [--only-I3] [--point-seconds 60] [--robust-seconds 300]
"""
import argparse
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def cmat(L):
    import numpy as np
    return np.array([[complex(*z) for z in row] for row in L])


def active_words(geo, rec, topk=40):
    """Words ranked by their largest normalized dual norm over the 17 W-SOCPs
    (lambda_min and 16 support functions); the top `topk` are returned."""
    import numpy as np
    import core
    score = np.zeros(geo.nw)
    sols = [core.solve_W(geo, objective='lmin')]
    for D in core.gellmann():
        for sg in (1, -1):
            sols.append(core.solve_W(geo, objective='support', D=sg * D))
    for s in sols:
        wd = s.get('word_duals')
        if wd is None:
            continue
        nrm = np.linalg.norm(wd, axis=1)
        if nrm.max() <= 0:
            continue
        score = np.maximum(score, nrm / nrm.max())
    order = np.argsort(-score)
    return [int(i) for i in order[:topk]], [float(score[i]) for i in order[:topk]]


def job(arg):
    for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
        os.environ[v] = '1'
    import numpy as np
    import core
    import fastcg as FG
    import povm_check as PC
    rec_in, opts = arg
    lib, idx = rec_in['lib'], rec_in['idx']
    m = len(idx)
    T = 44 // m
    t0 = time.time()
    out = {'lib': lib, 'idx': idx, 'm': m, 'T': T, 'W': rec_in['W'], 'source': rec_in['source']}
    try:
        al = core.alice_from(lib, idx)
        geo = core.Geo(al)
        C = PC.Config(al)
        nb = len(C.words)
        centre = np.eye(3, dtype=complex) / 3 if rec_in.get('I_in_W') else cmat(rec_in['G_lmin'])
        pts = [('centre', centre)]
        if rec_in['W'] != 'I3':
            ext = [cmat(P) for P in rec_in['extreme_points'] if P is not None]
            uniq = []
            for P in ext:
                if all(np.linalg.norm(P - Q) > 1e-5 for Q in uniq) and np.linalg.norm(P - centre) > 1e-5:
                    uniq.append(P)
            # well-spread subsample: the extreme points farthest from the centre first
            uniq.sort(key=lambda P: -np.linalg.norm(P - centre))
            uniq = uniq[:opts.get('max_ext', 16)]
            for k, P in enumerate(uniq):
                pts.append(('ext%d' % k, P))
            rng = np.random.default_rng(7)
            if len(uniq) >= 2:
                for k in range(opts.get('n_mix', 4)):
                    wts = rng.dirichlet(np.ones(len(uniq) + 1))
                    P = wts[0] * centre + sum(wq * Q for wq, Q in zip(wts[1:], uniq))
                    pts.append(('mix%d' % k, P))
            if rec_in.get('cond_ii_G') is not None:
                pts.append(('cond_ii', cmat(rec_in['cond_ii_G'])))
        covers = []
        # centre: complete column generation (seeded with the projective masks at I)
        cone = FG.FastCone(C, G=centre)
        res = FG.run_cg(C, cone, seconds=opts['centre_seconds'], seed_proj=bool(rec_in.get('I_in_W')),
                        node_budget=opts['node_budget'])
        centre_cols = res.pop('cols')
        val, centre_mu = PC.lp_dual(centre_cols, nb)
        covers.append({'point': 'centre', 'lb': res['best_lb'], 'complete': res['complete'],
                       'lp_restricted': res['lp_restricted'], 'iters': res['iters'], 'time': res['time'],
                       'schmidt': core.schmidt_info(centre)})
        out['centre_mu_support'] = int((centre_mu > 1e-9).sum())
        for name, P in pts[1:]:
            P = (P + P.conj().T) / 2
            P = P / np.trace(P).real
            cone = FG.FastCone(C, G=P)
            # (a) Farley bound at P with the centre's weights (one pricing round)
            best, bestT, U, nodes, exact = FG.price_deadline(C, centre_mu, cone, opts['node_budget'],
                                                             deadline=time.time() + opts['point_seconds'])
            info = {'point': name, 'lb_centre_weights': float(centre_mu.sum() / max(1.0, U)), 'U': float(U),
                    'exact_pricing': bool(exact), 'schmidt': core.schmidt_info(P)}
            info['lb'] = info['lb_centre_weights']
            info['complete'] = False
            # (b) if not conclusive, column generation at P seeded with the feasible centre columns
            if info['lb'] <= T + 1e-6 and opts['cg_seconds'] > 0:
                res = FG.run_cg(C, cone, seconds=opts['cg_seconds'], init_cols=centre_cols, filter_seeds=True,
                                mu0=centre_mu, node_budget=opts['node_budget'])
                res.pop('cols')
                info.update({'lb': max(info['lb'], res['best_lb']), 'complete': res['complete'],
                             'lp_restricted': res['lp_restricted'], 'iters': res['iters'], 'cg_time': res['time']})
            covers.append(info)
        out['covers'] = covers
        lbs = [c['lb'] for c in covers]
        out['min_point_lb'] = min(lbs)
        out['flag_point'] = [c['point'] for c in covers if c['lb'] <= T + 1e-6]
        # robust bound over W' (active words)
        if opts['robust_seconds'] > 0 and rec_in['W'] != 'I3':
            act, sc = active_words(geo, rec_in, topk=opts.get('topk', 40))
            out['n_active_words'] = len(act)
            out['active_score_min'] = sc[-1] if sc else None
            sup = rec_in['supports']
            L = core.gellmann()
            box = [(L[k], -sup[2 * k + 1] - 1e-7, sup[2 * k] + 1e-7) for k in range(8)]
            cone = FG.FastCone(C, box=box, wgeo=geo, wwords=act)
            tr = time.time()
            mu = centre_mu
            best, bestT, U, nodes, exact = FG.price_deadline(C, mu, cone, opts['robust_nodes'],
                                                             deadline=time.time() + opts['robust_seconds'])
            out['robust'] = {'mu_total': float(mu.sum()), 'U': float(U), 'best_found': float(best), 'exact_pricing': bool(exact),
                             'nodes': nodes, 'lb_all_W': float(mu.sum() / max(1.0, U)), 'nsolve': cone.nsolve,
                             'time': round(time.time() - tr, 1)}
            # the point of W' realizing the heaviest robust column: is it in W?  cover there
            if bestT is not None and out['robust']['lb_all_W'] <= T + 1e-6 and opts['cg_seconds'] > 0:
                Gs = cone.solve_G(bestT[1])
                if Gs is not None:
                    Gs = (Gs + Gs.conj().T) / 2
                    Gs = Gs / np.trace(Gs).real
                    inW = all(core.word_test(geo, Gs, wi)[0] for wi in range(geo.nw))
                    info = {'point': 'robust_argmax', 'in_W': bool(inW), 'schmidt': core.schmidt_info(Gs),
                            'heavy_weight': float(best)}
                    if inW:
                        conep = FG.FastCone(C, G=Gs)
                        bb, bT, UU, nn, ex = FG.price_deadline(C, centre_mu, conep, opts['node_budget'],
                                                               deadline=time.time() + opts['point_seconds'])
                        info['lb_centre_weights'] = float(centre_mu.sum() / max(1.0, UU))
                        res = FG.run_cg(C, conep, seconds=opts['cg_seconds'], init_cols=centre_cols, filter_seeds=True,
                                        node_budget=opts['node_budget'])
                        res.pop('cols')
                        info.update({'lb': max(info['lb_centre_weights'], res['best_lb']), 'complete': res['complete'],
                                     'iters': res['iters'], 'cg_time': res['time']})
                        covers.append(info)
                        out['min_point_lb'] = min(out['min_point_lb'], info['lb'])
                        if info['lb'] <= T + 1e-6:
                            out['flag_point'].append('robust_argmax')
                    else:
                        out['robust_argmax_not_in_W'] = info
    except Exception as e:
        import traceback
        out['err'] = repr(e) + traceback.format_exc()[-800:]
    out['time'] = round(time.time() - t0, 1)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--inp', default=os.path.join(HERE, 'results', 'classify.jsonl'))
    ap.add_argument('--out', default=os.path.join(HERE, 'results', 'wcover.jsonl'))
    ap.add_argument('--only', default=None, help='W class to run (I3, larger, nonempty-without-I)')
    ap.add_argument('--skip', default='', help='lib:i,j,k;... to skip')
    ap.add_argument('--centre-seconds', type=float, default=300)
    ap.add_argument('--point-seconds', type=float, default=20)
    ap.add_argument('--cg-seconds', type=float, default=60)
    ap.add_argument('--robust-seconds', type=float, default=60)
    ap.add_argument('--topk', type=int, default=40)
    ap.add_argument('--max-ext', type=int, default=16)
    ap.add_argument('--n-mix', type=int, default=4)
    ap.add_argument('--robust-nodes', type=int, default=3000)
    ap.add_argument('--node-budget', type=int, default=20000)
    args = ap.parse_args()
    jobs = {(j['lib'], tuple(j['idx'])): j for j in json.load(open(os.path.join(HERE, 'results', 'jobs.json')))}
    recs = [json.loads(l) for l in open(args.inp) if l.strip()]
    todo = [r for r in recs if r['W'] not in ('empty',)]
    if args.only:
        todo = [r for r in todo if r['W'] in args.only.split(',')]
    skip = set()
    for s in args.skip.split(';'):
        if s:
            lib, ids = s.split(':')
            skip.add((lib, tuple(int(t) for t in ids.split(','))))
    done = set()
    if os.path.exists(args.out):
        for l in open(args.out):
            r = json.loads(l)
            if 'err' not in r:
                done.add((r['lib'], tuple(r['idx'])))
    todo = [r for r in todo if (r['lib'], tuple(r['idx'])) not in done | skip]

    def icover(r):
        info = jobs[(r['lib'], tuple(r['idx']))]['I_info']
        v = info.get('I_full') or info.get('I_cg') or info.get('I_lb')
        return 1e9 if v is None else v
    todo.sort(key=lambda r: (r['m'] == 5 and False, icover(r)))
    opts = {'centre_seconds': args.centre_seconds, 'point_seconds': args.point_seconds, 'cg_seconds': args.cg_seconds,
            'robust_seconds': args.robust_seconds, 'robust_nodes': args.robust_nodes, 'node_budget': args.node_budget,
            'topk': args.topk, 'max_ext': args.max_ext, 'n_mix': args.n_mix}
    print('todo', len(todo), flush=True)
    import multiprocessing as mp
    ctx = mp.get_context('spawn')
    with open(args.out, 'a') as f, ctx.Pool(args.procs) as P:
        for rec in P.imap_unordered(job, [(r, opts) for r in todo]):
            f.write(json.dumps(rec) + '\n')
            f.flush()
            print(rec['lib'], rec['idx'], rec.get('min_point_lb'), rec.get('flag_point'), rec.get('robust', {}).get('lb_all_W'),
                  rec.get('err', '')[:200], rec['time'], flush=True)


if __name__ == '__main__':
    main()
