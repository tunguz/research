"""Assemble exact certificates into exact_certs.json (numpy/scipy only to FIND
them; checked by the standalone verify_exact_n3.py):
  decomp[w]  : I = sum c v v^dag/|v|^2, v in Q(w)^3 orthogonal to a ray of word w
  faces[w]   : H_w for the 18 plane-requiring words (step10) and c_w > 0
  pairs      : separating H for the 210 pairs of the 21-word clique (step11)"""
import os, sys, json
from fractions import Fraction as Fr
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
from scipy.optimize import linprog
import n3lib as L
import step3_columns_exactI as S3
af, ae = L.config_exact(); gen = L.Gen(ae)
gc = [S3.gram_coords(v) for v in gen.lines_e]
Gf = np.array(gc, dtype=float).T
decomp = {}
s8 = json.load(open(os.path.join(HERE, 'step8_exact18.json')))
for w in range(gen.nw):
    if str(w) in s8['words']:
        decomp[str(w)] = [{'v': t['v'], 'c': t['c']} for t in s8['words'][str(w)]['terms']]
        continue
    ls = [g for g in range(gen.nl) if (gen.masks[g] >> w) & 1]
    r = linprog(np.zeros(len(ls)), A_eq=Gf[:, ls], b_eq=np.array(S3.TARGET, float), bounds=(0, None), method='highs-ds')
    supp = [ls[k] for k in range(len(ls)) if r.x[k] > 1e-12]
    x = S3.exact_solve([gc[g] for g in supp], S3.TARGET)
    assert x is not None and all(t >= 0 for t in x)
    terms = []
    for g, c in zip(supp, x):
        if c == 0: continue
        v = gen.lines_e[g]
        n2 = sum(L.emul(t, L.econj(t))[0] for t in v)
        # coefficient for v v^dag / |v|^2 is c * |v|^2
        terms.append({'v': [[str(t[0]), str(t[1])] for t in v], 'c': str(c * n2)})
    decomp[str(w)] = terms
s10 = json.load(open(os.path.join(HERE, 'step10_exact_W.json')))
faces = {w: {'H': s10['per_word'][w]['H'], 'c': s10['coeffs'][w]} for w in s10['coeffs']}
s11 = json.load(open(os.path.join(HERE, 'step11_exact_clique.json')))
pairs = [{'pair': p['pair'], 'H': p.get('H')} for p in s11['pairs']]
json.dump({'lib': 'e57', 'idx': [10, 11, 12, 14, 16, 19], 'decomp': decomp, 'faces': faces,
           'clique': s11['clique_words'], 'pairs': pairs}, open(os.path.join(HERE, 'exact_certs.json'), 'w'))
print('decomp', len(decomp), 'faces', len(faces), 'pairs', len(pairs), 'pairs without H', sum(p['H'] is None for p in pairs))
