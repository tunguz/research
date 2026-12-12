#!/usr/bin/env python3
"""Positive controls for E2's lb7.py machinery (claim C6), at G = I.

Runs E2's own subset_cg (Farley column generation, FastCone oracle, best-first
pricing) on explicit Alice configurations with U = all words and a threshold
ABOVE the known answer, so the run only stops early if the bound overshoots:
  Cabello 5x9 (true value 9: 9 Bob settings suffice),
  seven-basis Fourier configuration (true value 7 at G = I).
A sound method must never report a bound above the true value; ideally it
approaches it.  The final weight vector is then re-priced by the independent
oracle of indep_farley.py.
Usage: controls_lb7.py OUT.json [--tl 240]"""
import argparse
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
E2 = os.path.join(ROOT, 'round2', 'e57', 'seven')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, E2)
sys.path.insert(0, os.path.join(ROOT, 'attack', 'povm', 'survivors'))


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


def run(name, alice, true_val, tl, budget):
    import warnings
    warnings.filterwarnings('ignore')
    from common import Config, PC
    import fastcone as FCn
    import lb7
    import indep_farley as IF
    t = time.time()
    C = Config(alice)
    C.proj_masks = list(C.candidate_masks(include_free=False))
    nb = len(C.words)
    cone = FCn.FastCone(PC.Cone(C, None))
    elig = [0] * nb
    for g, m in enumerate(cone.masks):
        x = m
        while x:
            low = x & -x
            elig[low.bit_length() - 1] |= 1 << g
            x ^= low
    U = list(range(nb))
    logf = open(os.path.join(HERE, 'controls_%s.log' % name), 'w')
    lb, lp, status, hist, bmu = lb7.subset_cg(C, cone, elig, U, true_val + 0.5, tl, budget, log=logf)
    logf.close()
    rec = {'name': name, 'true_value': true_val, 'n_words': nb, 'lb7_best_lb': lb, 'restricted_lp': lp,
           'status': status, 'iters': len(hist), 'hist_last': hist[-5:], 'overshoot': lb > true_val + 1e-6,
           'time_lb7': round(time.time() - t, 1)}
    if bmu:
        inst = IF.Instance(alice)
        mu = {int(w): float(x) for w, x in bmu['mu']}
        best, up, exact, nodes, bestT = IF.max_weight(inst, mu, 200000)
        S = sum(mu.values())
        rec.update({'best_mu_sum': S, 'best_mu_U_up_lb7': bmu['U_up'], 'indep_M_best': best, 'indep_M_upper': up,
                    'indep_exact': exact, 'indep_lb': S / max(1.0, up), 'indep_overshoot': S / max(1.0, up) > true_val + 1e-6,
                    'indep_oracle': inst.stats})
    rec['time'] = round(time.time() - t, 1)
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('out')
    ap.add_argument('--tl', type=float, default=240)
    ap.add_argument('--budget', type=int, default=4000)
    ap.add_argument('--which', default='cabello,fourier7')
    args = ap.parse_args()
    out = {}
    if os.path.exists(args.out):
        out = json.load(open(args.out))
    for name in args.which.split(','):
        al, tv = {'cabello': (cabello(), 9), 'fourier7': (fourier7(), 7)}[name]
        rec = run(name, al, tv, args.tl, args.budget)
        print(json.dumps(rec), flush=True)
        out[name] = rec
        json.dump(out, open(args.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
