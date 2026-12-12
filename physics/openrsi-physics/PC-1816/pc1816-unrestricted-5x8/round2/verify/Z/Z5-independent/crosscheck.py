"""Floating-point cross-checks (numerical):
(1) the exact separators in sepcert_results.json: min eigenvalue of the
    compression of H to a^perp (orthonormal basis) and tr(HG), in floats;
(2) the 6-word anticlique at G = I/3 of the Fourier class (point
    'mid(lmin,dir7+)' in pointsG_c000.json): for each of the 15 pairs, the
    primal cone membership G in cone{v v^dag} + sum PSD(a^perp) is tested
    directly with Clarabel (expect infeasible), and for contrast at a few
    pairs of words that are NOT in the anticlique."""
import json, math, sys, os
import numpy as np, scipy.sparse as sp, clarabel
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import zcheck as Z
CERTS = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/phasecopy/certs'
W = complex(-0.5, math.sqrt(3) / 2)
def cvec(v): return np.array([t[0] + t[1] * W for t in v], dtype=complex)
def cmat(Mf): return np.array([[float(p) + float(q) * W for (p, q) in row] for row in Mf])
def perpE(a):
    a = a / np.linalg.norm(a); P = np.eye(3) - np.outer(a, a.conj()); w, V = np.linalg.eigh(P); return V[:, w > 0.5]
out = {'separators': [], 'fourier_I3_pairs': []}
S = json.load(open('sepcert_results.json'))
for s in S:
    cert = json.load(open(os.path.join(CERTS, s['file'])))
    cols, bases = Z.build_config(cert)
    P = [q for q in cert['points'] if q['label'] == s['label']][0]
    G = cmat(Z.parse_matrix(P['G']))
    H = cmat(Z.parse_matrix(s['H_exact_pq']))
    mins = [float(np.linalg.eigvalsh(perpE(cvec(bases[x][o])).conj().T @ H @ perpE(cvec(bases[x][o]))).min()) for x, o in enumerate(s['word'])]
    tr = float(np.trace(H @ G).real)
    out['separators'].append({'file': s['file'], 'label': s['label'], 'min_compression_eig': min(mins), 'trHG': tr})
    print('sep', s['file'], s['label'], 'min compression eig %.3e' % min(mins), 'tr(HG) %.3e' % tr)

def herm9(M):
    return np.array([M[0,0].real, M[1,1].real, M[2,2].real, M[0,1].real, M[0,2].real, M[1,2].real, M[0,1].imag, M[0,2].imag, M[1,2].imag])
def pair_feasible(bases, w1, w2, G):
    R1 = [cvec(bases[x][o]) for x, o in enumerate(w1)]; R2 = [cvec(bases[x][o]) for x, o in enumerate(w2)]
    lines, commons = [], []
    for a in R1:
        for b in R2:
            c = np.cross(a, b)
            if np.linalg.norm(c) < 1e-9 * np.linalg.norm(a) * np.linalg.norm(b):
                if not any(np.linalg.norm(np.cross(a, d)) < 1e-9 for d in commons): commons.append(a)
            else:
                v = c.conj(); v = v / np.linalg.norm(v); lines.append(v)
    cols = [herm9(np.outer(v, v.conj())) for v in lines]
    nl = len(cols); ncm = len(commons)
    blocks = []
    for a in commons:
        E = perpE(a)
        basis = [np.array([[1,0],[0,0]]), np.array([[0,0],[0,1]]), np.array([[0,1],[1,0]]), np.array([[0,1j],[-1j,0]])]
        blocks.append([herm9(E @ B @ E.conj().T) for B in basis])
    n = nl + 4 * ncm
    Aeq = np.zeros((9, n))
    for k, c in enumerate(cols): Aeq[:, k] = c
    for j, bl in enumerate(blocks):
        for i in range(4): Aeq[:, nl + 4 * j + i] = bl[i]
    rows = [Aeq]; b = [herm9(G)]; cones = [clarabel.ZeroConeT(9)]
    if nl:
        A1 = np.zeros((nl, n)); A1[:, :nl] = -np.eye(nl); rows.append(A1); b.append(np.zeros(nl)); cones.append(clarabel.NonnegativeConeT(nl))
    for j in range(ncm):
        A2 = np.zeros((4, n)); c0 = nl + 4 * j
        A2[0, c0] = -1; A2[0, c0 + 1] = -1; A2[1, c0] = -1; A2[1, c0 + 1] = 1; A2[2, c0 + 2] = -2; A2[3, c0 + 3] = -2
        rows.append(A2); b.append(np.zeros(4)); cones.append(clarabel.SecondOrderConeT(4))
    A = sp.csc_matrix(np.vstack(rows)); bb = np.concatenate(b)
    st = clarabel.DefaultSettings(); st.verbose = False
    sol = clarabel.DefaultSolver(sp.csc_matrix((n, n)), np.zeros(n), A, bb, cones, st).solve()
    return str(sol.status), nl, ncm
cert = json.load(open(os.path.join(CERTS, 'pointsG_c000.json')))
cols, bases = Z.build_config(cert)
P = [q for q in cert['points'] if q['label'] == 'mid(lmin,dir7+)'][0]
G = cmat(Z.parse_matrix(P['G']))
assert np.allclose(G, np.eye(3) / 3)
from itertools import combinations
words = P['words']
for u, v in combinations(words, 2):
    st, nl, ncm = pair_feasible(bases, u, v, G)
    out['fourier_I3_pairs'].append({'pair': [u, v], 'status': st, 'n_lines': nl, 'n_common': ncm})
    print('I/3 anticlique pair', u, v, st, nl, ncm)
# contrast: random pairs of words at I/3 (most should be compatible = Solved)
rng = np.random.default_rng(1)
cnt = {}
for _ in range(40):
    u = list(rng.integers(0, 3, 7)); v = list(rng.integers(0, 3, 7))
    st, nl, ncm = pair_feasible(bases, u, v, G); cnt[st] = cnt.get(st, 0) + 1
out['contrast_random_pairs_at_I3'] = cnt
print('contrast random pairs at I/3:', cnt)
json.dump(out, open('crosscheck.json', 'w'), indent=1)
