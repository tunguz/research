#!/usr/bin/env python3
"""Third, floating-point cross-check with an independent ray source: rays and
bases taken directly from round one's search/library_sweep.py (numpy), H parsed
from the certificate.  Reports min eigenvalue of each plane compression
(orthonormal basis of a^perp from SVD) and of S = -sum H, both conventions.
Also records certificate statistics (max denominator, max |entry|)."""
import json, os, sys
from fractions import Fraction
import numpy as np
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/search')
import library_sweep as ls
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
certs = json.load(open(os.path.join(ROOT, 'round2/anystate/results/wcerts.json')))['certificates']
W = np.exp(2j * np.pi / 3)
L = {}
for n in ('e57', 'u12', 'gauss2', 'real2'):
    r = ls.library(n); L[n] = (r, ls.bases_of(r))
def perp_basis(a):
    _, _, vh = np.linalg.svd(a.conj()[None, :])
    return vh[1:].conj().T  # columns orthonormal, a^dag B = 0
out = []
for ci, c in enumerate(certs):
    lib, idx = c['lib'], c['idx']; rays, bases = L[lib]
    unit = W if lib == 'e57' else 1j
    dens = [Fraction(e).denominator for H in c['H'] for row in H for x in row for e in x]
    mx = max(abs(Fraction(e)) for H in c['H'] for row in H for x in row for e in x)
    Hs = [np.array([[float(Fraction(x[0])) + float(Fraction(x[1])) * unit for x in row] for row in H]) for H in c['H']]
    herm = max(np.abs(H - H.conj().T).max() for H in Hs)
    S = -sum(Hs); S = (S + S.conj().T) / 2
    lamS = np.linalg.eigvalsh(S).min(); normS = np.abs(np.linalg.eigvalsh(S)).max()
    rec = {'i': ci, 'lib': lib, 'idx': idx, 'nwords': len(c['words']), 'maxden': max(dens), 'maxabs': float(mx),
           'herm_err': float(herm), 'lamS_min': float(lamS), 'lamS_rel': float(lamS / normS)}
    for conv in ('u', 'conj'):
        worst = np.inf
        for w, H in zip(c['words'], Hs):
            Hn = H / max(1e-300, np.abs(np.linalg.eigvalsh((H + H.conj().T) / 2)).max())
            for k, o in enumerate(w):
                u = rays[bases[idx[k]][o]]
                a = u if conv == 'u' else u.conj()
                B = perp_basis(a)
                M = B.conj().T @ Hn @ B
                worst = min(worst, np.linalg.eigvalsh((M + M.conj().T) / 2).min())
        rec['plane_min_rel_' + conv] = float(worst)
    out.append(rec)
summ = {
 'n': len(out),
 'lamS_min_over_certs': min(r['lamS_min'] for r in out),
 'lamS_rel_min': min(r['lamS_rel'] for r in out),
 'plane_min_rel_u_worst': min(r['plane_min_rel_u'] for r in out),
 'n_plane_u_below_-1e-9': sum(r['plane_min_rel_u'] < -1e-9 for r in out),
 'n_plane_conj_below_-1e-6': sum(r['plane_min_rel_conj'] < -1e-6 for r in out),
 'herm_err_max': max(r['herm_err'] for r in out),
 'maxden_hist': {str(d): sum(r['maxden'] == d for r in out) for d in sorted(set(r['maxden'] for r in out))},
 'big': [{k: r[k] for k in ('lib', 'idx', 'nwords', 'maxden', 'maxabs', 'lamS_min', 'lamS_rel')} for r in out if r['nwords'] > 24],
 'max_nwords_excluding_big': max(r['nwords'] for r in out if r['nwords'] <= 24),
 'min_nwords': min(r['nwords'] for r in out),
 'smallest_lamS_rel': sorted([(r['lamS_rel'], r['lib'], r['idx']) for r in out])[:5],
}
print(json.dumps(summ, indent=1))
json.dump({'summary': summ, 'records': out}, open(os.path.join(HERE, 'float_crosscheck.json'), 'w'))
