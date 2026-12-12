#!/usr/bin/env python3
"""Recompute U = max_T mu(T) with the independent oracle/pricing (indep.py) for
the stored best_mu of every lb7_pass1 record, and the Farley bound
sum(mu)/max(1,U).  Checkpointed jsonl output.  Numerical."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import sys, json, time
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
SRC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/'

def job(arg):
    import warnings; warnings.filterwarnings('ignore')
    import indep as I
    rec, node_cap = arg
    t = time.time()
    R = I.library(); B = I.bases_of(R)
    o = I.Orbit(R, B, rec['idx'])
    bm = rec['best_mu']
    mu = {int(w): float(x) for w, x in bm['mu']}
    neg = [x for x in mu.values() if x < 0]
    summu = sum(mu.values())
    p = I.price(o, mu, U_claim=bm['U_up'], node_cap=node_cap)
    lb = summu / max(1.0, p['U'])
    return {'idx': rec['idx'], 'claimed_lb': rec['lb'], 'claimed_U_up': bm['U_up'], 'claimed_sum_mu': bm['sum_mu'],
            'claimed_exact_pricing': bm['exact_pricing'], 'stored_sum_mu': summu, 'supp': len(mu), 'neg_mu': len(neg),
            'min_mu': min(mu.values()), 'U_mine': p['U'], 'U_mine_exact': p['exact'], 'lb_mine': lb,
            'bestT_mine': p['bestT'], 'n_viol': p['n_viol'], 'viol': p['viol'], 'nodes': p['nodes'],
            'dropped_unexcludable': p['dropped_unexcludable'], 'oracle': o.stats,
            'n_lines': o.nl, 'n_gens': o.ng, 'time': time.time() - t}

if __name__ == '__main__':
    src, out, procs, node_cap = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    only = sys.argv[5] if len(sys.argv) > 5 else 'exact'
    recs = [json.loads(l) for l in open(src)]
    if only == 'exact':
        recs = [r for r in recs if r.get('best_mu') and r['best_mu']['exact_pricing']]
    elif only == 'inexact':
        recs = [r for r in recs if r.get('best_mu') and not r['best_mu']['exact_pricing']]
    done = set()
    if os.path.exists(out):
        for l in open(out):
            done.add(tuple(json.loads(l)['idx']))
    todo = [(r, node_cap) for r in recs if tuple(r['idx']) not in done]
    todo.sort(key=lambda a: a[0]['lb'])   # lowest bounds first
    print('todo', len(todo), flush=True)
    t = time.time()
    with open(out, 'a') as f, Pool(procs, maxtasksperchild=20) as P:
        for n, r in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), r['idx'], 'claimed lb %.5f U %.5f | mine U %.5f exact %s lb %.5f viol %d nodes %d calls %d lp %d odd %d cap %d %.1fs' % (
                r['claimed_lb'], r['claimed_U_up'], r['U_mine'], r['U_mine_exact'], r['lb_mine'], r['n_viol'], r['nodes'],
                r['oracle']['calls'], r['oracle']['lp'], r['oracle']['odd'], r['oracle']['cut_cap'], r['time']), flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)
