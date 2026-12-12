#!/usr/bin/env python3
"""NUMERICAL check of what the stored 'g' means, against the stored realisations.

For each of the 48 saved configurations (nonmax/results/greedy_rich.json), with
U[x][:, i] = phi_{x,i} (as in nonmax/real3.unpack), compute
  * the orthonormality residual  max_x || U_x^* U_x - I ||
  * the G-adjacency residual     max_edges | phi_u^* W phi_v |   for W = diag(g), diag(sqrt g), diag(1/g)
If 'g' is the metric of the realisation (Schmidt probabilities), only W = diag(g) should
give residuals at the solver tolerance (real3.TOL = 1e-20 on the squared residual sum).
Also builds the steered vectors s = Lambda conj(phi) with Lambda = diag(sqrt g) and checks
that (a) each setting's steered frame sums to G = diag(g), and (b) every edge is an
orthogonality between steered vectors.  This confirms s = sqrt(g) are the amplitudes.
Writes results/realization_meaning.json.
"""
import json
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
SAVED = os.path.join(ROOT, 'nonmax', 'results', 'greedy_rich.json')


def main():
    data = json.load(open(SAVED))
    rows = []
    for d in data:
        U = np.array(d['U_re']) + 1j * np.array(d['U_im'])
        assert U.shape == (5, 3, 3)
        g = np.array(d['g'], float)
        on = max(np.abs(U[x].conj().T @ U[x] - np.eye(3)).max() for x in range(5))
        res = {}
        for name, w in (('G=diag(g)', g), ('diag(sqrt g)', np.sqrt(g)), ('K=diag(1/g)', 1 / g)):
            r = 0.0
            for (x, i), (y, j) in d['edges']:
                r = max(r, abs(np.vdot(U[x][:, i], w * U[y][:, j])))
            res[name] = r
        Lam = np.sqrt(g)
        frame_err = 0.0
        steer_orth = 0.0
        for x in range(5):
            S = Lam[:, None] * U[x].conj()          # columns = steered vectors
            frame_err = max(frame_err, np.abs(S @ S.conj().T - np.diag(g)).max())
        for (x, i), (y, j) in d['edges']:
            sa = Lam * U[x][:, i].conj()
            sb = Lam * U[y][:, j].conj()
            steer_orth = max(steer_orth, abs(np.vdot(sa, sb)) / (np.linalg.norm(sa) * np.linalg.norm(sb)))
        rows.append(dict(seed=d['seed'], n_edges=len(d['edges']), orthonormality=float(on),
                         edge_residual={k: float(v) for k, v in res.items()},
                         steered_frame_sum_minus_G=float(frame_err),
                         steered_edge_cosine_max=float(steer_orth)))
    summ = dict(
        max_orthonormality=max(r['orthonormality'] for r in rows),
        max_edge_residual={k: max(r['edge_residual'][k] for r in rows) for k in rows[0]['edge_residual']},
        min_edge_residual_over_configs={k: min(r['edge_residual'][k] for r in rows) for k in rows[0]['edge_residual']},
        max_steered_frame_sum_minus_G=max(r['steered_frame_sum_minus_G'] for r in rows),
        max_steered_edge_cosine=max(r['steered_edge_cosine_max'] for r in rows),
    )
    print(json.dumps(summ, indent=1))
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    json.dump(dict(summary=summ, rows=rows), open(os.path.join(HERE, 'results', 'realization_meaning.json'), 'w'),
              indent=1)


if __name__ == '__main__':
    main()
