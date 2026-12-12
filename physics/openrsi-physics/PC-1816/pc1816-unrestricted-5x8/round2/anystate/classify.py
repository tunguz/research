#!/usr/bin/env python3
"""Step 1 of track N: decide W numerically for every configuration.

For each (lib, idx):
  1. maximize lambda_min(G) over W (all words; SOCP + one 6x6 PSD cone,
     Clarabel).  Infeasible -> W empty (no game at ANY state with any number
     of Bob settings).  t_max = 1/3 -> I/3 in W.
  2. if W is non-empty: support function of W in the 16 directions
     +-lambda_k (Gell-Mann).  All supports ~0 (and I/3 in W) -> W = {I/3}.
  3. if W is non-empty but I/3 is not in W: also test Schmidt condition (ii)
     (t I <= G <= 4 m^2 t I, m = number of inputs of the target shape: 13).
NUMERICAL.  Output: results/classify.jsonl (checkpointed, resumable).
Usage: classify.py [--procs 4] [--jobs results/jobs.json] [--out results/classify.jsonl]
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

SUP_TOL = 1e-6
T_TOL = 1e-7


def cpx(G):
    return [[[float(z.real), float(z.imag)] for z in row] for row in G]


def job(arg):
    for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
        os.environ[v] = '1'
    import numpy as np
    import core
    lib, idx, source = arg['lib'], arg['idx'], arg['source']
    t0 = time.time()
    rec = {'lib': lib, 'idx': idx, 'm': len(idx), 'source': source}
    try:
        geo = core.Geo(core.alice_from(lib, idx))
        r = core.solve_W(geo, objective='lmin')
        rec['lmin_status'] = r['status']
        if r['status'] not in core.SOLVED:
            # infeasible (or numerical trouble): keep the dual word support
            wd = r.get('word_duals')
            if wd is not None:
                nrm = np.linalg.norm(wd, axis=1)
                order = np.argsort(-nrm)
                top = [int(i) for i in order if nrm[i] > 1e-7 * max(1e-300, nrm.max())]
                rec['dual_support'] = top[:400]
                rec['dual_support_size'] = len(top)
            # confirm with a pure feasibility solve
            r2 = core.solve_W(geo, objective='feas')
            rec['feas_status'] = r2['status']
            rec['W'] = 'empty' if (r['status'] == 'PrimalInfeasible' and r2['status'] == 'PrimalInfeasible') else 'unclear'
        else:
            G = r['G']
            t = r['t']
            rec['tmax'] = t
            rec['G_lmin'] = cpx(G)
            rec['schmidt_lmin'] = core.schmidt_info(G)
            rec['I_in_W'] = bool(t > 1.0 / 3 - T_TOL)
            if arg.get('no_support'):
                rec['W'] = 'nonempty(I in W)' if rec['I_in_W'] else 'nonempty-without-I'
                rec['time'] = round(time.time() - t0, 3)
                return rec
            sups, pts = [], []
            for D in core.gellmann():
                for sg in (1, -1):
                    rr = core.solve_W(geo, objective='support', D=sg * D)
                    if rr['status'] not in core.SOLVED:
                        sups.append(None)
                        pts.append(None)
                        continue
                    sups.append(float(rr['value']))
                    pts.append(rr['G'])
            rec['supports'] = sups
            ok = [s for s in sups if s is not None]
            rec['max_abs_support'] = float(max(abs(s) for s in ok)) if ok else None
            if rec['I_in_W'] and ok and len(ok) == 16 and rec['max_abs_support'] < SUP_TOL:
                rec['W'] = 'I3'
            else:
                rec['W'] = 'larger' if rec['I_in_W'] else 'nonempty-without-I'
                rec['extreme_points'] = [cpx(P) if P is not None else None for P in pts]
                pur = [float(np.real(np.trace(P @ P))) for P in pts if P is not None]
                rec['max_purity_sampled'] = max(pur) if pur else None
                rec['min_lmin_sampled'] = float(min(np.linalg.eigvalsh(P)[0] for P in pts if P is not None)) if pur else None
            if not rec['I_in_W']:
                r3 = core.solve_W(geo, objective='lmin', cond_ratio=4 * 13 ** 2)
                rec['cond_ii_status'] = r3['status']
                if r3['status'] in core.SOLVED:
                    rec['cond_ii_G'] = cpx(r3['G'])
                    rec['cond_ii_schmidt'] = core.schmidt_info(r3['G'])
    except Exception as e:  # pragma: no cover
        import traceback
        rec['W'] = 'error'
        rec['err'] = repr(e) + traceback.format_exc()[-800:]
    rec['time'] = round(time.time() - t0, 3)
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--procs', type=int, default=4)
    ap.add_argument('--jobs', default=os.path.join(HERE, 'results', 'jobs.json'))
    ap.add_argument('--out', default=os.path.join(HERE, 'results', 'classify.jsonl'))
    ap.add_argument('--limit', type=int, default=0)
    ap.add_argument('--no-support', action='store_true', help='only lambda_min / feasibility (no support functions)')
    args = ap.parse_args()
    jobs = json.load(open(args.jobs))
    prio = {'e57_six': 0, 'five_untested': 1, 'near5': 2, 'ext6_real2': 3, 'ext6_gauss2': 4, 'ext6_u12': 5}
    jobs.sort(key=lambda j: (prio.get(j['source'], 9), j['m']))
    done = set()
    if os.path.exists(args.out):
        for l in open(args.out):
            try:
                r = json.loads(l)
                done.add((r['lib'], tuple(r['idx'])))
            except Exception:
                pass
    todo = [j for j in jobs if (j['lib'], tuple(j['idx'])) not in done]
    if args.limit:
        todo = todo[:args.limit]
    if args.no_support:
        todo = [dict(j, no_support=True) for j in todo]
    print('todo', len(todo), 'done', len(done), flush=True)
    import multiprocessing as mp
    ctx = mp.get_context('spawn')
    t0 = time.time()
    n = 0
    with open(args.out, 'a') as f, ctx.Pool(args.procs) as P:
        for rec in P.imap_unordered(job, todo, chunksize=4):
            f.write(json.dumps(rec) + '\n')
            f.flush()
            n += 1
            if n % 100 == 0:
                print(n, 'done %.0fs' % (time.time() - t0), flush=True)
    print('finished', n, '%.0fs' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
