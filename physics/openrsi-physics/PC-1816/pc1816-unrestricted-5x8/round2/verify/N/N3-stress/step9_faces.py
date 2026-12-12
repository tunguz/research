"""Supporting hyperplanes at I of K(w) for the 18 plane-requiring words: H with
tr H = 0, H|a_x-perp >= 0 for every ray a_x of w.  Complementary slackness with
the exact decompositions of step8 gives linear equations; compute their null
space numerically, then rationalise and verify exactly (step10)."""
import os, sys, json
from fractions import Fraction as Fr
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
import n3lib as L
om = np.exp(2j*np.pi/3)
af, ae = L.config_exact(); gen = L.Gen(ae)
rays = [[np.array([L.ecomplex(t) for t in r]) for r in B] for B in ae]
cert = json.load(open(os.path.join(HERE, 'step8_exact18.json')))
def hmat(h):
    M = np.zeros((3,3), complex); M[0,0], M[1,1], M[2,2] = h[0], h[1], h[2]
    for k, (i, j) in enumerate(((0,1),(0,2),(1,2))):
        M[i,j] = h[3+2*k] + 1j*h[4+2*k]; M[j,i] = np.conj(M[i,j])
    return M
def ubasis(a):
    an = a/np.linalg.norm(a); _, _, vh = np.linalg.svd(an.conj()[None, :]); return np.array([vh[1].conj(), vh[2].conj()]).T
res = {}
for ws, rec in cert['words'].items():
    word = rec['word']
    rows = []
    # tr H = 0
    rows.append(np.array([1,1,1,0,0,0,0,0,0], float))
    for t, inc in zip(rec['terms'], rec['incidences']):
        v = np.array([float(Fr(p)) + float(Fr(q))*om for p, q in t['v']])
        for (xx, oo) in [p for p in inc if word[p[0]] == p[1]]:
            U = ubasis(rays[xx][oo])
            # U^dag H v = 0 (2 complex eqs) when v in a_x-perp and H|a_x-perp PSD with v^dag H v = 0
            for r in range(2):
                re_row, im_row = np.zeros(9), np.zeros(9)
                for k in range(9):
                    e = np.zeros(9); e[k] = 1
                    z = U[:, r].conj() @ hmat(e) @ v
                    re_row[k], im_row[k] = z.real, z.imag
                rows += [re_row, im_row]
    A = np.array(rows)
    _, s, vt = np.linalg.svd(A)
    null = vt[np.sum(s > 1e-9):]
    info = {'nullity': int(len(null)), 'sing_tail': s[-3:].tolist()}
    if len(null) == 1:
        H = hmat(null[0])
        # sign: PSD on all six planes
        comps = [np.linalg.eigvalsh(ubasis(rays[x][o]).conj().T @ H @ ubasis(rays[x][o])) for x, o in enumerate(word)]
        if min(c.min() for c in comps) < -1e-9:
            H = -H; comps = [-c[::-1] for c in comps]
        info['min_comp_eig'] = float(min(c.min() for c in comps))
        Hn = H / np.abs(H).max()
        info['H'] = [[[float(Hn[i,j].real), float(Hn[i,j].imag)] for j in range(3)] for i in range(3)]
    res[ws] = info
    print(ws, info.get('nullity'), info.get('min_comp_eig'))
json.dump(res, open(os.path.join(HERE, 'step9_faces.json'), 'w'), indent=1)
