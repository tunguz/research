#!/usr/bin/env python3
"""Collect the F1-1 stress-check outputs into results.json and check the control's
uncovered weight-1 leaf (it must meet W_A: no dual certificate, I/3 test)."""
import json, os
import numpy as np
from indep import Conf
from dualcert import Dual, hv
from scipy.optimize import nnls

H = os.path.dirname(os.path.abspath(__file__))


def load(f):
    p = os.path.join(H, f)
    return json.load(open(p)) if os.path.exists(p) else None


def main():
    C = Conf()
    mp, d = C.map_track_generators()
    D = Dual(C, [tuple(w) for w in d['W_A_words']])
    res = {'claim': 'F1-1', 'folder': H}
    for r in ('tau1', 'status', 'dist'):
        s = load('dualcert_%s.json' % r)
        if s:
            s = {k: v for k, v in s.items() if k != 'not_certified'} | {'n_not_certified': len(s['not_certified'])}
        res['dual_certificates_' + r] = s
    res['controls'] = load('controls.json')
    res['weights_orbits'] = load('weights_orbits.json')
    for cname in ('logic_dfs_control_2088.json', 'logic_orb_control_2088.json'):
      ctl = load(cname)
      chk = []
      if ctl:
          for u in ctl.get('uncovered_first', []):
              E = u['elig']
              st, x, c = D.solve(E)
              M = []
              for g in E:
                  if g < C.nl:
                      M.append(hv(np.outer(C.lines[g], C.lines[g].conj())))
                  else:
                      U = C.U[g - C.nl]
                      for P in [np.outer(U[:, 0], U[:, 0].conj()), np.outer(U[:, 1], U[:, 1].conj()),
                                np.outer(U[:, 0] + U[:, 1], (U[:, 0] + U[:, 1]).conj()) / 2,
                                np.outer(U[:, 0] + 1j * U[:, 1], (U[:, 0] + 1j * U[:, 1]).conj()) / 2]:
                          M.append(hv(P))
              _, resid = nnls(np.array(M).T, hv(np.eye(3) / 3))
              chk.append({'weight_x2088': u['weight_x2088'], 'size_T': len(u['T']), 'n_elig': len(E),
                          'dual_s_min': float(c['s']), 'certified_missing': bool(c['s_repaired'] < -1e-9),
                          'I3_in_cone_residual': float(resid)})
          res[cname[:-5]] = {k: v for k, v in ctl.items() if k != 'uncovered_first'} | {'uncovered_leaf_checks': chk}
    for f in ('logic_orb_2089.json', 'logic_dfsb_2089.json'):
        res[f[:-5]] = load(f)
    res['partial_runs'] = load('partial_runs.json')
    res['milp_attempts'] = {'logic_control_2088 (objective MILP, HiGHS)': load('logic_control_2088.json'),
                            'logic_feas_2089 (feasibility MILP)': 'stopped by me after 10+ lazy iterations (HiGHS too slow); inconclusive, superseded by the DFS checks'}
    res['verdict'] = {'refuted': False, 'overstated': False,
        'summary': ('All 5098 recorded missing decisions (2467 from the tau=1.0001 run, 1275 + 1356 from the 7/6 runs) carry float-verified '
                    'dual separating certificates (worst repaired s = -9.08e-5, |Y| <= 3.01). Two independent searches on an independent '
                    'rebuild (own orbital B&B: 11528 nodes; non-orbital forcing DFS with orbit-representative fixing: 127798 nodes) find no '
                    'word set of weight > 1 outside the images of the certified missing sets. Controls: threshold-1 runs find exactly the '
                    'tight weight-1 sets (I/3 in their cones); the I/3 integer cover has 7 sets of exact weight 1 covering all 2187 words; '
                    'meeting sets are never certified; Cabello 5x9 gives 9 at G = I with the shared tools. Label stays numerical '
                    '(float certificates, not exact arithmetic).')}
    json.dump(res, open(os.path.join(H, 'results.json'), 'w'), indent=1, default=str)
    print(json.dumps(res, indent=1, default=str)[:6000])


if __name__ == '__main__':
    main()
