#!/usr/bin/env python3
"""Re-examine W for classes whose W-emptiness certificate failed: cutting-plane
max lambda_min with Clarabel, the final word set re-solved with SCS, and a
retry of the exact certificate with more words / a larger entry bound.
Usage: rescan.py CLASS [CLASS ...]  -> data/rescan_<class>.json, certs/wempty_cNNN.json if found
"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common as CM  # noqa: E402
import cert_gen as CG  # noqa: E402
import scan as SC  # noqa: E402
import wext as WX  # noqa: E402
from evaluator import Config  # noqa: E402


def main():
    classes = {c['class']: c for c in json.load(open(os.path.join(CM.HERE, 'data', 'z6c_classes.json')))}
    for k in map(int, sys.argv[1:]):
        c = classes[k]
        t0 = time.time()
        EC = CG.ExactClass(c['seed'], c['gen'])
        C = Config(EC.al)
        rng = np.random.default_rng(0)
        S0 = SC.check_at(C, None)
        r, S = WX.cut_loop(C, list(S0), 'lmin', rng, max_rounds=80, add=10)
        rec = {'class': k, 'rep': c['rep'], 'clarabel': {kk: (float(v) if isinstance(v, (float, np.floating)) else v)
                                                          for kk, v in r.items() if kk != 'G'}, 'n_words': len(S)}
        if r.get('G') is not None:
            ev = np.linalg.eigvalsh(r['G'])
            rec['eig'] = ev.tolist()
            rec['W_cut'] = {'W': 'nonempty', 'tmax': float(ev[0]), 'eig': ev.tolist(), 'cut_words': S}
            rec['W_rescan'] = 'nonempty'
        else:
            # cross-check infeasibility with SCS
            import cvxpy as cp
            import wset
            G, cons = wset.build_W(C, [C.words[w] for w in S])
            t = cp.Variable()
            prob = cp.Problem(cp.Maximize(t), cons + [G - t * np.eye(3) >> 0])
            try:
                prob.solve(solver=cp.SCS, eps=1e-7, max_iters=200000)
                rec['scs_status'] = prob.status
                rec['scs_t'] = None if t.value is None else float(t.value)
            except Exception as e:
                rec['scs_status'] = 'error ' + repr(e)
            cert = None
            for bound in (50.0, 500.0):
                cert, info = CG.certify(EC, [C.words[w] for w in S], at_I=False, bound=bound)
                rec['cert_try_%d' % int(bound)] = info
                if cert is not None:
                    break
            if cert is not None:
                hdr = CG.class_header(EC)
                hdr.update({'class': k, 'rep': c['rep'], 'members': c['members']})
                json.dump({'kind': 'wempty', **hdr, 'words': cert['words'], 'H': cert['H'], 'den': cert['den'],
                           'eps': cert['eps']}, open(os.path.join(CM.HERE, 'certs', 'wempty_c%03d.json' % k), 'w'))
            rec['W_rescan'] = 'empty (certified)' if cert is not None else 'empty numerically, no certificate'
            rec['W_cut'] = {'W': 'empty', 'cut_words': S}
        rec['time'] = round(time.time() - t0, 1)
        json.dump(rec, open(os.path.join(CM.HERE, 'data', 'rescan_%d.json' % k), 'w'), default=float)
        print(k, c['rep'], rec['W_rescan'], rec.get('eig'), rec.get('scs_status'), '%.0fs' % rec['time'], flush=True)


if __name__ == '__main__':
    main()
