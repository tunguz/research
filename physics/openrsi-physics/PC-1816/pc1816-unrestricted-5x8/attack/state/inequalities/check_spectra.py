#!/usr/bin/env python3
"""Compare the three spectral exclusions and re-check the README claim on saved spectra.

Exclusions (s = Schmidt amplitudes sorted, g = s^2; a state is EXCLUDED if it can
support no pseudo-telepathy game of the given size):
  L  (nonmax/README lemma):   g1 > 4 max(g2, g3)        <=>  s1 > 2 s2
  (i)  followup triangle:     s1 >= s2 + s3
  (ii) followup finite-input: s1 > 2 m s3,  m = |X| + |Y|
Part 1: region areas in the (x, y) = (s2/s1, s3/s1) triangle 0 <= y <= x <= 1 (exact
        formulas cross-checked by Monte Carlo), for m = 13 (5x8, 6x7) and m = 15 (4x11).
Part 2: the 48 saved numerical spectra nonmax/results/greedy_rich.json (5 Alice
        settings, 8 Bob settings -> m = 13).  README claim: triangle excludes nine,
        incl. seeds 1026 and 1027 which the older test does not exclude.
Writes results/spectra.json.
"""
import json
import os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
SAVED = os.path.join(HERE, '..', '..', '..', 'nonmax', 'results', 'greedy_rich.json')


def classify(s, m):
    s = np.sort(np.asarray(s, float))[::-1]
    g = s ** 2
    return dict(L=bool(g[0] > 4 * max(g[1], g[2])),
                i=bool(s[0] >= s[1] + s[2]),
                ii=bool(s[0] > 2 * m * s[2]))


def areas(m, n_mc=2_000_000, seed=3):
    # exact areas inside T = {0 <= y <= x <= 1} (area 1/2)
    a = 1.0 / (2 * m)
    exact = dict(T=0.5,
                 L=1 / 8,                    # y <= x < 1/2
                 i=1 / 4,                    # x + y <= 1
                 ii=a - a * a / 2,           # y < a, y <= x <= 1
                 ii_minus_i=a * a / 2,       # y < a, x > 1 - y
                 L_minus_i=0.0)
    rng = np.random.default_rng(seed)
    x, y = rng.random(n_mc), rng.random(n_mc)
    keep = y <= x
    x, y = x[keep], y[keep]
    L = x < 0.5
    I = x + y <= 1
    II = y < a
    mc = dict(L=L.mean() / 2, i=I.mean() / 2, ii=II.mean() / 2,
              ii_minus_i=(II & ~I).mean() / 2, L_minus_i=(L & ~I).mean() / 2)
    return exact, mc


def main():
    out = {}
    for m in (13, 15):
        ex, mc = areas(m)
        out['areas_m%d' % m] = dict(exact_fraction_of_T={k: v / 0.5 for k, v in ex.items()},
                                    monte_carlo_fraction_of_T={k: float(v / 0.5) for k, v in mc.items()})
    # examples
    ex = {}
    for name, s in [('(1,1,1/30)', [1, 1, 1 / 30]), ('(1,0.3,0.3)', [1, .3, .3]), ('(1,0.6,0.3)', [1, .6, .3]),
                    ('(2,1,1) boundary', [2, 1, 1]), ('(1,1,0) rank 2', [1, 1, 0]), ('(1,0.98,0.04)', [1, .98, .04])]:
        ex[name] = classify(s, 13)
    out['examples_m13'] = ex
    # saved spectra
    data = json.load(open(SAVED))
    rows = []
    for d in data:
        g = np.array(d['g'], float)
        s = np.sqrt(g)
        c = classify(s, 13)
        ss = np.sort(s)[::-1]
        rows.append(dict(seed=d['seed'], s_sorted_normalised=list(ss / ss[0]), **c,
                         s1_minus_s2_minus_s3=float(ss[0] - ss[1] - ss[2]), s1_over_s3=float(ss[0] / ss[2])))
    out['saved'] = dict(n=len(rows),
                        excluded_by_i=[r['seed'] for r in rows if r['i']],
                        excluded_by_L=[r['seed'] for r in rows if r['L']],
                        excluded_by_ii_m13=[r['seed'] for r in rows if r['ii']],
                        excluded_by_i_not_L=[r['seed'] for r in rows if r['i'] and not r['L']],
                        excluded_by_L_not_i=[r['seed'] for r in rows if r['L'] and not r['i']],
                        max_s1_over_s3=max(r['s1_over_s3'] for r in rows),
                        rows=rows)
    print(json.dumps({k: v for k, v in out.items() if k != 'saved'}, indent=1))
    print(json.dumps({k: v for k, v in out['saved'].items() if k != 'rows'}, indent=1))
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    json.dump(out, open(os.path.join(HERE, 'results', 'spectra.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
