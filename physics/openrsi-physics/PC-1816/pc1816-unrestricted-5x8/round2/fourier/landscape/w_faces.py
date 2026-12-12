#!/usr/bin/env python3
"""W structure: (1) min G33 over W and the face {G33 = min}; (2) max G33 and
that face; (3) exact membership checks of snapped special points; (4) the
symmetric segment diag(g,g,1-2g) cap W; (5) stabilisers.  Full 2187-word SDPs
(Clarabel).  Output w_faces.json."""
import json, numpy as np, time
from fl_common import *
S = Setup(); sym = S.symmetries(); L = gellmann()
t0 = time.time()
A = json.load(open('w_map.jsonl.active.json'))
P = GProblem(S)
for w in A: P.add_word(w)   # W_A relaxation; maximisers verified against all words below
def inW(G):
    fc = FastCone(S, 3 * G / np.trace(G).real, tol=1e-6)
    return sum(1 for w in range(NW) if not fc.feasible(S.elig_word[w]))
res = {}
D33 = np.diag([0, 0, 1.0]).astype(complex)
st, G, obj, _ = P.solve(D=D33)
res['min_G33'] = {'status': st, 'value': float(obj), 'eig': np.linalg.eigvalsh(G).tolist(), 'unexcludable_at_maximiser': inW(G)}
st, G, obj, _ = P.solve(D=-D33)
res['max_G33'] = {'status': st, 'value': float(-obj), 'G': [[[float(z.real), float(z.imag)] for z in r] for r in G], 'unexcludable_at_maximiser': inW(G)}
gmin, gmax = res['min_G33']['value'], res['max_G33']['value']
print('G33 range', gmin, gmax, '%.0fs' % (time.time() - t0), flush=True)
# face at min G33: maximise 16 Gell-Mann directions subject to G33 <= gmin + 1e-9
a33 = herm_vec(D33)
face_min = []
for k in range(8):
    for sg in (1, -1):
        st, G, obj, _ = P.solve(D=-sg * L[k], extra_lin=[(a33, gmin + 1e-9)])
        face_min.append({'dir': k, 'sign': sg, 'status': st, 'support': float(-obj) if obj is not None else None,
                         'dist_I3': float(np.linalg.norm(G - np.eye(3) / 3)) if G is not None else None})
res['face_min_G33'] = face_min
print('face min G33: max dist from I/3 over 16 directions', max(f['dist_I3'] or 0 for f in face_min), flush=True)
# face at max G33: extent in the 8 directions subject to G33 >= gmax - 1e-9
face_max = []
for k in range(8):
    for sg in (1, -1):
        st, G, obj, _ = P.solve(D=-sg * L[k], extra_lin=[(-a33, -(gmax - 1e-9))])
        face_max.append({'dir': k, 'sign': sg, 'status': st, 'support': float(-obj) if obj is not None else None,
                         'G': None if G is None else [[[float(z.real), float(z.imag)] for z in r] for r in G],
                         'eig': None if G is None else np.linalg.eigvalsh(G).tolist()})
res['face_max_G33'] = face_max
print('face max G33 done', flush=True)
# symmetric segment
Dl8 = L[7]
seg = []
for sg in (1, -1):
    st, G, obj, _ = P.solve(D=-sg * Dl8)
    seg.append({'sign': sg, 'status': st, 'value': float(-obj), 'diag': np.real(np.diag(G)).tolist()})
res['lambda8_extent'] = seg
# snapped special points: are all words excludable (cone test per word)?
def allwords(G):
    fc = FastCone(S, 3 * G / np.trace(G).real, tol=1e-7)
    bad = [w for w in range(NW) if not fc.feasible(S.elig_word[w])]
    return len(bad)
z0 = -(np.sqrt(21) - 3) / 20; z8 = (2 * np.sqrt(3) - 3) / 10
pts = {'I3': np.eye(3) / 3, 'd334': np.diag([.3, .3, .4]), 'X0': np.array([[.3, z0, 0], [z0, .3, 0], [0, 0, .4]]),
       'X8': np.array([[.3, z8, 0], [z8, .3, 0], [0, 0, .4]]), 'X10': np.diag([4, 3, 4]) / 11}
res['special_points'] = {}
for nm, G in pts.items():
    G = G.astype(complex)
    res['special_points'][nm] = {'unexcludable_words_tol1e-7': allwords(G), 'stab': len(S.stabilizer(G)),
                                 'eig': np.linalg.eigvalsh(G).tolist()}
    # slightly outside along the ray from I/3
    Gout = np.eye(3) / 3 + 1.002 * (G - np.eye(3) / 3)
    if nm != 'I3':
        res['special_points'][nm]['unexcludable_at_1.002x'] = allwords(Gout)
print(json.dumps(res['special_points']), flush=True)
json.dump(res, open('w_faces.json', 'w'), indent=1)
print('done %.0fs' % (time.time() - t0))
