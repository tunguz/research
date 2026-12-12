#!/usr/bin/env python3
"""Informational: numerical margins of the (exactly verified) pairW certificates.
min over pair lines of v^dag H v/|v|^2, min eigenvalue of H on a-perp (orthonormal
basis) for common rays and for every word matrix, and eigenvalues of
N = -(H_pair + sum H_j).  Count of exactly tight constraints is from exact arithmetic."""
import json, os, sys, itertools
import numpy as np
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_check as ic
out = {}
for tag, fn in [('c152', 'pairsW_c152.json'), ('c157', 'pairsW_c157.json'), ('c098', 'pairsW_c098.json')]:
    cert = json.load(open(os.path.join(ic.CERTDIR, fn)))
    cols = [[ic.Q(Fr(p), Fr(q)) for p, q in col] for col in cert['seed_columns_Zomega']]
    bases = ic.build_config(cols, tuple(cert['gen']))
    F = lambda M: np.array([[z.c() for z in row] for row in M])
    def perpmin(H, a):
        a = np.array([t.c() for t in a]); a = a / np.linalg.norm(a)
        P = np.eye(3) - np.outer(a, a.conj())
        w, V = np.linalg.eigh(P)
        B = V[:, w > 0.5]
        return float(np.linalg.eigvalsh(B.conj().T @ H @ B).min())
    lines, commons, words_m, Neig = [], [], [], []
    tight_lines = 0
    for c in cert['pairs']:
        Hq = ic.parse_mat(c['H_pair']); H = F(Hq)
        for a in ic.rays(bases, c['pair'][0]):
            for b in ic.rays(bases, c['pair'][1]):
                if ic.same_ray(a, b):
                    commons.append(perpmin(H, a))
                else:
                    v = ic.cross([t.cj() for t in a], [t.cj() for t in b])
                    q = ic.quad(Hq, v)
                    tight_lines += (q == 0)
                    vf = np.array([t.c() for t in v])
                    lines.append(float((vf.conj() @ H @ vf).real / np.linalg.norm(vf) ** 2))
        S = H.copy()
        for w, Hj in zip(c['words'], c['H']):
            Hf = F(ic.parse_mat(Hj)); S = S + Hf
            for a in ic.rays(bases, w):
                words_m.append(perpmin(Hf, a))
        Neig.extend(np.linalg.eigvalsh(-S).tolist())
    out[tag] = {'min_pair_line_value': min(lines), 'n_pair_lines': len(lines), 'n_exactly_tight_pair_lines': int(tight_lines),
                'min_common_ray_perp_eig': min(commons) if commons else None, 'n_common': len(commons),
                'min_word_perp_eig': min(words_m), 'n_word_ray_checks': len(words_m),
                'N_eig_min': min(Neig), 'N_eig_max': max(Neig)}
    print(tag, out[tag])
json.dump(out, open('margins.json', 'w'), indent=1)
