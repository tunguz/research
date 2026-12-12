#!/usr/bin/env python3
"""Map a piece certificate through an exact symmetry of the configuration
(monomial P diag(1, zeta^a, zeta^b), optionally composed with conjugation):
words -> image words, Hermitian matrices H -> U H U^+ (or U conj(H) U^+).
The image certificate is re-verified independently by verify_piece.py.
Usage: cert_transform.py CERT.json SYM_INDEX OUT.json   (or 'all' -> OUT_PREFIX_k.json for a
       set of symmetries mapping the piece's extra half-spaces to distinct images)"""
import json
import sys

from geom import Geometry
from exact_cuts import act_exact


def to_int(M):
    return [[tuple(int(t) for t in M[i][j]) for j in range(3)] for i in range(3)]


def to_list(K):
    return [[list(K[i][j]) for j in range(3)] for i in range(3)]


def transform(geo, cert, sym):
    wp = sym['word_perm']

    def wmap(w):
        return list(geo.words[wp[geo.widx[tuple(w)]]])

    out = dict(cert)
    out['weighted_words'] = [[wmap(w), wt] for w, wt in cert['weighted_words']]
    out['cuts'] = [{'word': (None if c['word'] is None else wmap(c['word'])),
                    'H': to_list(act_exact(sym, to_int(c['H'])))} for c in cert['cuts']]
    out['extra'] = [to_list(act_exact(sym, to_int(X))) for X in cert.get('extra', [])]
    out['separators'] = [dict(s, Kp=to_list(act_exact(sym, to_int(s['Kp'])))) for s in cert['separators']]
    out['symmetry'] = {'P': list(sym['P']), 'd': list(sym['d']), 'conj': sym['conj']}
    return out


def main():
    geo = Geometry()
    syms = geo.symmetries()
    cert = json.load(open(sys.argv[1]))
    if sys.argv[2] == 'all':
        seen = {}
        for k, s in enumerate(syms):
            t = transform(geo, cert, s)
            key = json.dumps(sorted(json.dumps(X) for X in t['extra']))
            if key not in seen:
                seen[key] = k
                json.dump(t, open('%s_%d.json' % (sys.argv[3], len(seen) - 1), 'w'))
        print('distinct images of the piece:', len(seen))
    else:
        t = transform(geo, cert, syms[int(sys.argv[2])])
        json.dump(t, open(sys.argv[3], 'w'))


if __name__ == '__main__':
    main()
