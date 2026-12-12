#!/usr/bin/env python3
"""Z5 audit, follow-up: points whose largest distance to a single-word cone
was in (THR, 1e-6] in scanW (below the scan's flag threshold).  Recompute the
far words with tolerance THR and try exact non-membership certificates
(same method as certW.py).  Writes notinWgrey_<file>.json (format readable by
verify_notinW.py).  Usage: grey_points.py THR
"""
import glob
import itertools
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_check_points as IC  # noqa: E402
import scanW as SW  # noqa: E402
import certW as CW  # noqa: E402


def main():
    thr = float(sys.argv[1])
    for f in sorted(glob.glob(os.path.join(HERE, 'scanW_pointsG_*.json'))):
        sc = json.load(open(f))
        grey = [p for p in sc['points'] if 'max_dist' in p and thr < p['max_dist'] <= sc['tol']]
        if not grey:
            continue
        cert = json.load(open(os.path.join(CW.CERTS, sc['file'])))
        bases = IC.build(cert)
        m = len(bases)
        fl = [[np.array([IC.cpx(t) for t in v]) for v in B] for B in bases]
        Uc = {(x, o): SW.perp_U(fl[x][o]) for x in range(m) for o in range(3)}
        Gs = {P['label']: P['G'] for P in cert['points'] if P.get('lower_bound_settings') is not None}
        out = {'source': sc['file'], 'name': sc['name'], 'threshold': thr, 'points': []}
        for p in grey:
            Gx = [[IC.E(*z) for z in row] for row in Gs[p['label']]]
            Gf = np.array([[IC.cpx(t) for t in row] for row in Gx])
            far = []
            for w in itertools.product(range(3), repeat=m):
                d, s = SW.dist_to_word_cone(Gf, [Uc[(x, o)] for x, o in enumerate(w)])
                if d > thr:
                    far.append((list(w), d))
            far.sort(key=lambda r: -r[1])
            got = []
            for w, d in far[:2]:
                Hn, sv = CW.find_H(Gf, [Uc[(x, o)] for x, o in enumerate(w)])
                rec = {'word': w, 'dist_numerical': d, 'sdp_margin': sv, 'exact_ok': False}
                if Hn is not None:
                    for den in (10 ** 8, 10 ** 10, 10 ** 12, 10 ** 14):
                        H = CW.round_H(Hn, den)
                        ok = IC.is_herm(H) and all(IC.psd_perp(H, bases[x][o]) for x, o in enumerate(w))
                        t = IC.trace_prod(H, Gx)
                        ok = ok and t[1] == 0 and t[0] < 0
                        if ok:
                            rec.update({'exact_ok': True, 'den': den, 'trHG': str(t[0]),
                                        'H': [[[str(z[0]), str(z[1])] for z in row] for row in H]})
                            break
                got.append(rec)
            out['points'].append({'label': p['label'], 'G': Gs[p['label']], 'eig': p['eig'], 'n_far': len(far),
                                  'words': got, 'not_in_W_exact': any(r['exact_ok'] for r in got)})
            print(sc['name'], p['label'], 'max dist %.2e' % p['max_dist'], 'far', len(far),
                  [(r['word'], '%.1e' % r['dist_numerical'], r['exact_ok']) for r in got], flush=True)
        json.dump(out, open(os.path.join(HERE, 'notinWgrey_%s' % sc['file']), 'w'), indent=1)


if __name__ == '__main__':
    main()
