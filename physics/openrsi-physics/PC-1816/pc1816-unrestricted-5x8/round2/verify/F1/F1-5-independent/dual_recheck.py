#!/usr/bin/env python3
"""Re-solve every non-meeting set whose Clarabel distance solve ended 'AlmostSolved'
and record the primal AND dual objective values (the dual objective is a lower bound
on the distance up to dual feasibility tolerance), with tighter settings.
Also report the distances of the sets the track decided by 'AlmostPrimalInfeasible'
or by its rank<3 shortcut.  Writes dual_recheck.json."""
import glob, json, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import wa_dist as WD
import clarabel

def main():
    Mo = WD.Model()
    R = np.load(os.path.join(HERE, 'closed_reps_600.npz')); Es, sizes = R['E'], R['sizes']
    recs = []
    for f in sorted(glob.glob(os.path.join(HERE, 'wa_dist_p*.jsonl'))):
        recs += [json.loads(l) for l in open(f)]
    byk = {r['k']: r for r in recs}
    # monkeypatch: capture the solution object to read obj_val_dual
    todo = [r for r in recs if r['status'] != 'Solved' and r['dist'] > 1e-6]
    out = []
    orig = clarabel.DefaultSolver
    cap = {}
    class Wrap:
        def __init__(self, *a):
            self.s = orig(*a)
        def solve(self):
            sol = self.s.solve(); cap['sol'] = sol; return sol
    WD_clar = clarabel
    clarabel.DefaultSolver = Wrap
    t0 = time.time()
    for r in todo:
        d, st, g1, g2 = Mo.dist(Es[r['k']], tol=1e-9)
        sol = cap['sol']
        out.append({'k': r['k'], 'size': r['size'], 'dist_first': r['dist'], 'primal': float(sol.obj_val), 'dual': float(sol.obj_val_dual), 'status': str(sol.status)})
    clarabel.DefaultSolver = orig
    lb = min(o['dual'] for o in out) if out else None
    # track decisions
    mp = json.load(open(os.path.join(HERE, 'compare_track_reps.json')))['track_index_to_my_index']
    TR = os.path.join(HERE, '..', '..', '..', 'fourier', 'landscape')
    trecs = [json.loads(l) for l in open(os.path.join(TR, 'pool600_wtest.jsonl'))]
    api = [byk[mp[str(t['i'])]]['dist'] for t in trecs if t.get('status') == 'AlmostPrimalInfeasible']
    rk = [byk[mp[str(t['i'])]]['dist'] for t in trecs if t.get('why') == 'rank<3']
    pi = [byk[mp[str(t['i'])]]['dist'] for t in trecs if t.get('status') == 'PrimalInfeasible']
    res = {'n_rechecked_almost': len(out), 'min_dual_objective_lower_bound': lb,
           'statuses_after_recheck': {s: sum(1 for o in out if o['status'] == s) for s in set(o['status'] for o in out)},
           'max_primal_dual_gap': max(abs(o['primal'] - o['dual']) for o in out) if out else None,
           'track_AlmostPrimalInfeasible': {'n': len(api), 'min_my_dist': min(api)},
           'track_rank_lt3_shortcut': {'n': len(rk), 'min_my_dist': min(rk)},
           'track_PrimalInfeasible': {'n': len(pi), 'min_my_dist': min(pi)},
           'smallest_dual_10': sorted([(o['dual'], o['primal'], o['k'], o['size'], o['status']) for o in out])[:10],
           'time_s': time.time() - t0}
    json.dump({'summary': res, 'items': out}, open(os.path.join(HERE, 'dual_recheck.json'), 'w'), indent=1)
    print(json.dumps(res, indent=1))

if __name__ == '__main__':
    main()
