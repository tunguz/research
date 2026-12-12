#!/usr/bin/env python3
"""Sanity checks on the meaning and provenance of the stored spectra (numerical).

1. Interpretation of g.  For each saved configuration, the stored Alice bases
   U[x] (columns phi_{x,i}) must be unitary and every stored edge (u,v) must be
   G-adjacent, phi_u^* G phi_v = 0, with G = diag(g).  If the stored g were the
   inverse metric K = G^{-1} (or stale) these residuals would not vanish.  We
   report the max residual with G = diag(g) and, as a control, with diag(1/g)
   and with diag(sqrt g).  Under the convention of nonmax/real3.py
   (Lambda = diag(sqrt g), steered vector Lambda conj(phi)), G-adjacency is
   exactly cross-setting orthogonality of steered vectors, so g = Schmidt
   probabilities and s = sqrt(g) = Schmidt amplitudes (up to scale).
2. Provenance.  Edge counts and cov8 in the JSON must match greedy_rich.log.
3. Agreement with the track's own output results/spectra.json (read only).
"""
import json
import re
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SRC = ROOT / 'nonmax' / 'results' / 'greedy_rich.json'
LOG = ROOT / 'nonmax' / 'results' / 'greedy_rich.log'
TRACK = ROOT / 'attack' / 'state' / 'inequalities' / 'results' / 'spectra.json'


def main():
    data = json.loads(SRC.read_text())
    out = {'per_seed': []}
    worst = {'unitarity': 0.0, 'G': 0.0, 'invG': 0.0, 'sqrtG': 0.0}
    min_ctrl = {'invG': np.inf, 'sqrtG': np.inf}
    for r in data:
        U = np.array(r['U_re']) + 1j * np.array(r['U_im'])
        g = np.array(r['g'])
        P = U.shape[0]
        un = max(np.abs(U[x].conj().T @ U[x] - np.eye(3)).max() for x in range(P))

        def res(w):
            vals = []
            for (x, i), (y, j) in r['edges']:
                a, b = U[x][:, i], U[y][:, j]
                vals.append(abs(np.sum(np.conj(a) * w * b)))
            return max(vals) if vals else 0.0

        rG, rK, rS = res(g), res(1 / g), res(np.sqrt(g))
        worst['unitarity'] = max(worst['unitarity'], un)
        worst['G'] = max(worst['G'], rG)
        worst['invG'] = max(worst['invG'], rK)
        worst['sqrtG'] = max(worst['sqrtG'], rS)
        min_ctrl['invG'] = min(min_ctrl['invG'], rK)
        min_ctrl['sqrtG'] = min(min_ctrl['sqrtG'], rS)
        out['per_seed'].append(dict(seed=r['seed'], n_edges=len(r['edges']), unitarity=un,
                                    max_res_G=rG, max_res_invG=rK, max_res_sqrtG=rS))
    out['worst'] = worst
    out['min_control_residual'] = min_ctrl
    print('max |U^*U - I| over all configs        :', f"{worst['unitarity']:.2e}")
    print('max edge residual with G = diag(g)     :', f"{worst['G']:.2e}")
    print('min over configs of max residual, 1/g  :', f"{min_ctrl['invG']:.2e}")
    print('min over configs of max residual, sqrtg:', f"{min_ctrl['sqrtG']:.2e}")

    # provenance vs log
    pat = re.compile(r'seed (\d+): (\d+) edges, steered-basis coverage with 8 settings (\d+)/243')
    logd = {int(a): (int(b), int(c)) for a, b, c in pat.findall(LOG.read_text())}
    mism = [r['seed'] for r in data if logd.get(r['seed']) != (len(r['edges']), r['cov8'])]
    out['log_entries'] = len(logd)
    out['log_mismatches'] = mism
    print('log entries:', len(logd), ' JSON/log mismatches:', mism)

    # agreement with the track's output (read only)
    if TRACK.exists():
        t = json.loads(TRACK.read_text())['saved']
        mine = json.loads((HERE / 'results' / 'c5_spectra.json').read_text())['summary']
        agree = (sorted(t['excluded_by_i']) == mine['tri_excluded'] and
                 sorted(t['excluded_by_L']) == mine['old_excluded'] and
                 sorted(t['excluded_by_ii_m13']) == mine['ii_m13_excluded'] and
                 abs(t['max_s1_over_s3'] - float(mine['max_s1_over_s3'])) < 1e-12)
        out['agrees_with_track_output'] = agree
        print('agrees with track results/spectra.json:', agree)

    (HERE / 'results').mkdir(exist_ok=True)
    (HERE / 'results' / 'consistency.json').write_text(json.dumps(out, indent=1, default=float))


if __name__ == '__main__':
    main()
