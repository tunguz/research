#!/usr/bin/env python3
"""Z5 audit: exact certificates that a certified sample point G is NOT in W.

For a point G (exact, from a track-Z pointsG file) and a word w flagged by
scanW.py, find H (own CVXPY/Clarabel SDP) with H|a^perp >= 0 for every ray a
of w and tr(H G) < 0, round H to Q(omega), and check it EXACTLY with the
helpers of indep_check_points.py.  Then w is not excludable at G (no Bob
setting can exclude w), so G is not in W.
Usage: certW.py scanW_<file>.json [max_words_per_point]
Writes notinW_<file>.json in this folder.
"""
import json
import os
import sys
from fractions import Fraction as Fr

import numpy as np
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_check_points as IC  # noqa: E402
import scanW as SW  # noqa: E402

CERTS = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/phasecopy/certs'
S3 = 3 ** 0.5


def to_qw(z, den):
    # z = p + q*omega, omega = -1/2 + i sqrt3/2  ->  q = 2 Im z / sqrt3, p = Re z + q/2
    q = 2 * z.imag / S3
    p = z.real + q / 2
    return (Fr(p).limit_denominator(den), Fr(q).limit_denominator(den))


def round_H(Hn, den):
    Hn = (Hn + Hn.conj().T) / 2
    H = [[None] * 3 for _ in range(3)]
    for i in range(3):
        H[i][i] = (Fr(Hn[i, i].real).limit_denominator(den), Fr(0))
        for j in range(i + 1, 3):
            H[i][j] = to_qw(Hn[i, j], den)
            H[j][i] = IC.cj(H[i][j])
    return H


def find_H(Gf, Us):
    """maximize -tr(H G) s.t. H|a^perp >= 0, |H_ij| <= 1; then shift by eta*I
    (eta = min(1e-7, margin/10)) so that rounding keeps H|a^perp >= 0."""
    H = cp.Variable((3, 3), hermitian=True)
    cons = [U.conj().T @ H @ U >> 0 for U in Us]
    cons += [cp.abs(cp.real(H)) <= 1, cp.abs(cp.imag(H)) <= 1]
    pr = cp.Problem(cp.Maximize(-cp.real(cp.trace(H @ Gf))), cons)
    pr.solve(solver=cp.CLARABEL, tol_gap_abs=1e-12, tol_gap_rel=1e-12, tol_feas=1e-12)
    if H.value is None or pr.value is None or pr.value <= 0:
        return None, None if pr.value is None else float(pr.value)
    t = float(pr.value)
    eta = min(1e-7, t / 10)
    return H.value + eta * np.eye(3), t


def main():
    scan = json.load(open(sys.argv[1]))
    kmax = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    cert = json.load(open(os.path.join(CERTS, scan['file'])))
    bases = IC.build(cert)
    m = len(bases)
    fl = [[np.array([IC.cpx(t) for t in v]) for v in B] for B in bases]
    Gs = {P['label']: P['G'] for P in cert['points'] if P.get('lower_bound_settings') is not None}
    out = {'source': scan['file'], 'name': scan['name'], 'statement':
           'for each listed point G: word w with H (Q(omega)) s.t. H|a^perp >= 0 for all rays a of w and '
           'tr(H G) < 0, checked exactly => w not excludable at G => G not in W', 'points': []}
    for P in scan['points']:
        if not P.get('far_words'):
            continue
        Gx = [[IC.E(*z) for z in row] for row in Gs[P['label']]]
        Gf = np.array([[IC.cpx(t) for t in row] for row in Gx])
        got = []
        for w, d, st in P['far_words'][:kmax]:
            Us = [SW.perp_U(fl[x][o]) for x, o in enumerate(w)]
            Hn, sv = find_H(Gf, Us)
            rec = {'word': w, 'dist_numerical': d, 'sdp_margin': sv, 'exact_ok': False}
            if Hn is not None:
                for den in (10 ** 6, 10 ** 8, 10 ** 10, 10 ** 12):
                    H = round_H(Hn, den)
                    rays = [bases[x][o] for x, o in enumerate(w)]
                    ok = IC.is_herm(H) and all(IC.psd_perp(H, a) for a in rays)
                    t = IC.trace_prod(H, Gx)
                    ok = ok and t[1] == 0 and t[0] < 0
                    if ok:
                        rec.update({'exact_ok': True, 'den': den, 'trHG': str(t[0]),
                                    'H': [[[str(z[0]), str(z[1])] for z in row] for row in H]})
                        break
            got.append(rec)
        out['points'].append({'label': P['label'], 'G': Gs[P['label']], 'eig': P['eig'], 'words': got,
                              'not_in_W_exact': any(r['exact_ok'] for r in got)})
        print(scan['name'], P['label'], [(r['word'], '%.2e' % r['dist_numerical'], r['exact_ok']) for r in got], flush=True)
    out['n_points_not_in_W_exact'] = sum(p['not_in_W_exact'] for p in out['points'])
    json.dump(out, open(os.path.join(HERE, 'notinW_%s' % scan['file']), 'w'), indent=1)
    print('points certified outside W:', out['n_points_not_in_W_exact'], 'of', len(out['points']), 'flagged')


if __name__ == '__main__':
    main()
