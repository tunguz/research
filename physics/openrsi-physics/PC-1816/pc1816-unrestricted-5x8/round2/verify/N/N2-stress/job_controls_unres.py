#!/usr/bin/env python3
"""(a) Positive controls at G = I with BOTH track N's FastCone and the generous
GenCone: Cabello 5x9 (expect 9), seven-basis Fourier configuration (expect 7).
(b) Unresolved orbit e57 [10,11,12,14,16,19]: re-price track N's saved final
mu (results/unresolved_cg2.json) at G = I with the generous distance test.
Output: controls_unres.json in this folder."""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import stress_lib as SL  # noqa: E402
import numpy as np  # noqa: E402
import core  # noqa: E402
import fastcg as FG  # noqa: E402
import povm_check as PC  # noqa: E402


def cabello():
    w = np.exp(2j * np.pi / 3)
    F = [np.array([1, w, w * w]) / np.sqrt(3), np.array([1, 1, 1]) / np.sqrt(3), np.array([w * w, w, 1]) / np.sqrt(3)]

    def flip(v, k):
        v = v.copy(); v[k] = -v[k]; return v
    return [list(np.eye(3).astype(complex)), F, [flip(c, 2) for c in F], [flip(c, 1) for c in F], [flip(c, 0) for c in F]]


def fourier7():
    om = np.exp(2j * np.pi / 3)
    z = np.exp(2j * np.pi / 6)
    F = [np.array([1, om ** k, om ** (2 * k)]) / np.sqrt(3) for k in range(3)]
    al = [list(np.eye(3).astype(complex))]
    for b in range(6):
        D = np.diag([1, 1, z ** b])
        al.append([D @ f for f in F])
    return al


def main():
    out = {}
    for name, al in (('cabello', cabello()), ('fourier7', fourier7())):
        C = PC.Config(al)
        rec = {}
        for kind in ('trackN_FastCone', 'generous_GenCone'):
            t = time.time()
            cone = FG.FastCone(C, G=np.eye(3)) if kind.startswith('trackN') else SL.GenCone(C, G=np.eye(3), eps=1e-6)
            res = FG.run_cg(C, cone, seconds=400, seed_proj=True)
            res.pop('cols')
            rec[kind] = {'best_lb': res['best_lb'], 'complete': res['complete'], 'lp': res['lp_restricted'],
                         'iters': res['iters'], 'time': round(time.time() - t, 1)}
            if kind.startswith('generous'):
                rec[kind]['status_count'] = cone.status_count
            print(name, kind, rec[kind], flush=True)
        out[name] = rec
        json.dump(out, open(os.path.join(HERE, 'controls_unres.json'), 'w'), indent=1)
    # (b) unresolved orbit
    d = json.load(open(os.path.join(SL.ANY, 'results', 'unresolved_cg2.json')))
    al = core.alice_from(d['lib'], d['idx'])
    C = PC.Config(al)
    assert [list(w) for w in C.words] == [list(w) for w in d['words']], 'word order differs'
    mu = np.array(d['final_mu'])
    t = time.time()
    cone = SL.GenCone(C, G=np.eye(3), eps=1e-6)
    best, bestT, U, nodes, exact = SL.price(C, mu, cone, deadline=time.time() + 900)
    # distances of the sets of the heaviest few found by the generous test
    out['unresolved_generous_reprice'] = {'sum_mu': float(mu.sum()), 'best': float(best), 'U': float(U), 'exact': bool(exact),
                                          'nodes': nodes, 'nsolve': cone.nsolve, 'status_count': cone.status_count,
                                          'farley_lb': float(mu.sum() / max(1.0, U)), 'bestT_words': None if bestT is None else list(bestT[0]),
                                          'n_borderline_accepted(0<dist<=eps)': sum(1 for v in cone.dist.values() if 0 < v <= cone.eps),
                                          'time': round(time.time() - t, 1)}
    print(out['unresolved_generous_reprice'], flush=True)
    json.dump(out, open(os.path.join(HERE, 'controls_unres.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
