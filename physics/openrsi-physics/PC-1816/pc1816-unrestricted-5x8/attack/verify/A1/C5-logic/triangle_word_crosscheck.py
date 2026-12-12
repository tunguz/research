#!/usr/bin/env python3
"""NUMERICAL cross-check that the triangle exclusion means what it says on the stored data.

For each of the 48 saved configurations (nonmax/results/greedy_rich.json):
  * amplitudes s = sqrt(g) (Lambda = diag(s)); Alice rays a_{x,i} = conj(phi_{x,i}) as in
    ../search (Bob vectors b resolve G = diag(g); a pair is impossible iff <a,b> = 0);
  * filtered first-axis weight of Alice outcome (x,i):
        c_{x,i} = s1 |a_1|^2 / sum_j s_j |a_j|^2     (axis = largest amplitude)
    and the triangle-selected word w_x = argmax_i c_{x,i};
  * explicit separating functional (derived from the filtered-frame proof):
        H = Lambda^{-1/2}(e1 e1^* - I/2)Lambda^{-1/2}  ~  diag(1/s1, -1/s2, -1/s3)
    For every nonzero b orthogonal to a selected ray, b^* H b < 0 whenever c > 1/2,
    while tr(H G) = s1 - s2 - s3.  If tr(HG) >= 0 the word w cannot be excluded by any
    Bob POVM (G would be a sum of b b^* with b^* H b < 0).
  * independent SDP (CVXPY/Clarabel): is G in sum_x PSD(a_{x,w_x}^perp)?  (= can some Bob
    POVM exclude w).  Expected infeasible for the nine triangle-excluded seeds.
Writes results/triangle_word_crosscheck.json.  Numerical (floating point + SDP).
"""
import json
import os
import warnings

import numpy as np

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
SAVED = os.path.join(ROOT, 'nonmax', 'results', 'greedy_rich.json')


def plane_basis(a):
    _, _, vh = np.linalg.svd(a.conj()[None, :])
    return np.array([vh[1].conj(), vh[2].conj()]).T      # columns span a^perp


def sdp_excludable(G, rays):
    import cvxpy as cp
    Ys = [cp.Variable((2, 2), hermitian=True) for _ in rays]
    expr = 0
    for Y, a in zip(Ys, rays):
        U = plane_basis(a)
        expr = expr + U @ Y @ U.conj().T
    prob = cp.Problem(cp.Minimize(0), [expr == G] + [Y >> 0 for Y in Ys])
    prob.solve(solver=cp.CLARABEL)
    return prob.status


def main():
    data = json.load(open(SAVED))
    rows = []
    for d in data:
        U = np.array(d['U_re']) + 1j * np.array(d['U_im'])
        g = np.array(d['g'], float)
        order = np.argsort(-g)                       # axis permutation: largest amplitude first
        g = g[order]
        s = np.sqrt(g)
        G = np.diag(g)
        rays = []
        cmax = []
        for x in range(5):
            A = np.conj(U[x])[order, :]              # columns a_{x,i} in permuted coordinates
            w = s[:, None] * np.abs(A) ** 2
            c = w[0] / w.sum(axis=0)
            i = int(np.argmax(c))
            cmax.append(float(c[i]))
            rays.append(A[:, i])
        H = np.diag([1 / s[0], -1 / s[1], -1 / s[2]])
        comp_max_eig = max(float(np.linalg.eigvalsh(plane_basis(a).conj().T @ H @ plane_basis(a)).max())
                           for a in rays)
        trHG = float(np.trace(H @ G).real)
        row = dict(seed=d['seed'], min_selected_c=min(cmax), trHG_eq_s1_minus_s2_minus_s3=trHG,
                   max_eig_H_on_selected_planes=comp_max_eig)
        if trHG >= 0:
            row['certificate_ok'] = bool(comp_max_eig < 0 and min(cmax) > 0.5)
            row['sdp_status_word_excludable'] = sdp_excludable(G, rays)
        rows.append(row)
    tri = sorted(r['seed'] for r in rows if r['trHG_eq_s1_minus_s2_minus_s3'] >= 0)
    summ = dict(triangle_seeds=tri,
                all_certificates_ok=all(r.get('certificate_ok', True) for r in rows),
                sdp_statuses={r['seed']: r['sdp_status_word_excludable'] for r in rows if 'sdp_status_word_excludable' in r})
    print(json.dumps(summ, indent=1))
    for r in rows:
        if 'certificate_ok' in r:
            print(r)
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    json.dump(dict(summary=summ, rows=rows), open(os.path.join(HERE, 'results', 'triangle_word_crosscheck.json'), 'w'),
              indent=1)


if __name__ == '__main__':
    main()
