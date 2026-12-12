#!/usr/bin/env python3
"""Standalone exact re-check (standard library only) of notinW_*.json:
for each listed point G of a track-Z pointsG file and each stored (word, H):
H Hermitian over Q(omega), H|a^perp >= 0 for every ray a of the word
(explicit orthogonal basis of a^perp, 2x2 Gram test), tr(H G) < 0.
=> the word is not excludable at G => G is not in W (no perfect game there).
The point G is re-read from the track's certificate file and compared.
Usage: python3 -B verify_notinW.py notinW_pointsG_cXXX.json [...]
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_check_points as IC  # noqa: E402  (exact helpers; stdlib only at import)

CERTS = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/phasecopy/certs'


def main():
    tot = 0
    for f in sys.argv[1:]:
        d = json.load(open(f))
        cert = json.load(open(os.path.join(CERTS, d['source'])))
        bases = IC.build(cert)
        Gsrc = {P['label']: P['G'] for P in cert['points'] if P.get('lower_bound_settings') is not None}
        for P in d['points']:
            assert P['G'] == Gsrc[P['label']], 'point differs from the track file'
            G = [[IC.E(*z) for z in row] for row in P['G']]
            ok_any = False
            for r in P['words']:
                if not r.get('exact_ok'):
                    continue
                H = [[IC.E(*z) for z in row] for row in r['H']]
                w = r['word']
                assert len(w) == len(bases)
                ok = IC.is_herm(H) and all(IC.psd_perp(H, bases[x][o]) for x, o in enumerate(w))
                t = IC.trace_prod(H, G)
                ok = ok and t[1] == 0 and t[0] < 0
                print('%s %s %-18s word %s: %s (tr HG = %.3e, lower bound recorded in track file: %s)' % (
                    d['source'], d['name'], P['label'], w, 'NOT IN W (exact)' if ok else 'FAILED', float(t[0]),
                    [Q.get('lower_bound_settings') for Q in cert['points'] if Q['label'] == P['label']][0]))
                ok_any |= ok
            tot += ok_any
    print('points proven outside W:', tot)


if __name__ == '__main__':
    main()
