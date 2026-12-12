#!/usr/bin/env python3
"""EXACT dead-word certificates for the configurations flagged dead by
dead_scan.py (Farkas lemma of survivors/exact_dead_words.py):
a Hermitian H with tr(H) < 0 whose compressions to a_x^perp are PSD for
every ray a_x of an Alice word w shows that no Bob POVM excludes w at G = I
(each rank-one Bob effect b b^dag that annihilates some a_x has
b^dag H b >= 0; the effects sum to I, which would give tr H >= 0).
Hence the configuration admits no pseudo-telepathy game at the maximally
entangled state for ANY number of Bob settings.

Rays: exact Z[w] (e57) or Gaussian-rational (gauss2) vectors recovered from
the library by the round-one helpers (imported, not modified).  H: numerical
dual SDP with a margin, rounded to Q(w) / Q(i) with denominator DEN, then
verified in Fraction arithmetic (tr H < 0; each 2x2 compression in an exact
cross-product basis of a^perp has positive diagonal, nonnegative det).
Several dead words / margins / denominators are tried in turn.
Usage: exact_certs.py DEAD.jsonl OUT.jsonl [procs]"""
import json
import os
import sys
import time
from fractions import Fraction as F
from multiprocessing import Pool

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
SURV = os.path.join(ROOT, 'attack', 'povm', 'survivors')
sys.path.insert(0, SURV)
sys.path.insert(0, os.path.join(ROOT, 'search'))
_S = {}


def mods(lib):
    import numpy as np
    import library_sweep as LS
    if lib == 'e57':
        import exact_dead_words as M
    else:
        import exact_dead_words_qi as M
    if _S.get('lib') != lib:
        LS.init(lib)
        _S['lib'] = lib
        _S['ER'] = [M.exact_ray(v) for v in LS.RAYS]
        _S['RAYS'] = list(LS.RAYS)
        _S['BASES'] = list(LS.BASES)
    return M


def dual_numeric(rays_c, margin):
    import numpy as np
    import cvxpy as cp
    H = cp.Variable((3, 3), hermitian=True)
    cons = [H << np.eye(3), H >> -np.eye(3)]
    for a in rays_c:
        _, _, vh = np.linalg.svd(a.conj()[None, :])
        U = np.array([vh[1].conj(), vh[2].conj()]).T
        cons.append(U.conj().T @ H @ U >> margin * np.eye(2))
    p = cp.Problem(cp.Minimize(cp.real(cp.trace(H))), cons)
    try:
        p.solve(solver=cp.CLARABEL)
    except Exception:
        return None
    if p.status not in ('optimal', 'optimal_inaccurate') or p.value is None or p.value > -1e-6:
        return None
    return H.value


def certify(lib, rays_e, rays_c, margin, den):
    """Round the numerical dual to the field and verify exactly (copy of the
    verification logic of exact_dead_words(.qi).certify with DEN and margin
    as parameters).  Returns the certificate dict or None."""
    import numpy as np
    M = mods(lib)
    Hn = dual_numeric(rays_c, margin)
    if Hn is None:
        return None
    H = [[None] * 3 for _ in range(3)]
    if lib == 'e57':
        def rat(z):            # z ~ p + q w, w = -1/2 + i sqrt(3)/2
            q = F(round(z.imag / (np.sqrt(3) / 2) * den), den)
            p = F(round((z.real + float(q) / 2) * den), den)
            return (p, q)
        is_real = lambda x: x[1] == 0
        nrm = M.nrm
        form = M.herm_form
    else:
        def rat(z):
            return (F(round(z.real * den), den), F(round(z.imag * den), den))
        is_real = lambda x: x[1] == 0
        nrm = M.nrm
        form = M.form
    for i in range(3):
        H[i][i] = (F(round(Hn[i, i].real * den), den), F(0))
        for j in range(i + 1, 3):
            H[i][j] = rat(Hn[i, j])
            H[j][i] = M.conj(H[i][j])
    tr = M.add(M.add(H[0][0], H[1][1]), H[2][2])
    if not (is_real(tr) and tr[0] < 0):
        return None
    for a in rays_e:
        ae = tuple((F(t[0]), F(t[1])) for t in a)
        b1, b2 = M.perp_basis(ae)
        Id = [[(F(int(i == j)), F(0)) for j in range(3)] for i in range(3)]
        for b in (b1, b2):
            if form(Id, ae, b) != (F(0), F(0)):
                return None
        if form(Id, b1, b1) == (F(0), F(0)) or form(Id, b2, b2) == (F(0), F(0)):
            return None
        m11 = form(H, b1, b1); m22 = form(H, b2, b2); m12 = form(H, b1, b2)
        if not (is_real(m11) and is_real(m22)):
            return None
        det = m11[0] * m22[0] - nrm(m12)
        if not (m11[0] > 0 and m22[0] > 0 and det >= 0):
            return None
    return {'trace': str(tr[0]), 'H': [[[str(H[i][j][0]), str(H[i][j][1])] for j in range(3)] for i in range(3)],
            'margin': margin, 'den': den}


def job(rec):
    import warnings
    warnings.filterwarnings('ignore')
    import numpy as np
    lib, idx = rec['lib'], rec['idx']
    t = time.time()
    M = mods(lib)
    ER, RAYS, BASES = _S['ER'], _S['RAYS'], _S['BASES']
    out = {'lib': lib, 'idx': idx, 'n_dead_numerical': rec['n_dead'], 'certified_word': None, 'attempts': 0}
    for word, v in rec['dead_examples'][:12]:
        rid = [BASES[b][o] for b, o in zip(idx, word)]
        rays_e = [ER[i] for i in rid]
        rays_c = [RAYS[i] for i in rid]
        for margin, den in ((2e-3, 10 ** 6), (5e-4, 10 ** 7), (1e-4, 10 ** 8), (1e-5, 10 ** 9)):
            out['attempts'] += 1
            c = certify(lib, rays_e, rays_c, margin, den)
            if c is not None:
                out['certified_word'] = {'word': list(word), 'rays': [[list(map(str, z)) for z in ER[i]] for i in rid],
                                         'ray_indices': rid, 'dual_value_numeric': v, 'certificate': c}
                break
        if out['certified_word']:
            break
    out['time'] = time.time() - t
    return out


def main():
    src, outp = sys.argv[1], sys.argv[2]
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    recs = [json.loads(l) for l in open(src) if l.strip()]
    recs = [r for r in recs if not r.get('err') and r.get('n_dead', 0) > 0]
    done = set()
    if os.path.exists(outp):
        for l in open(outp):
            r = json.loads(l)
            if r.get('certified_word'):
                done.add((r['lib'], tuple(r['idx'])))
    todo = [r for r in recs if (r['lib'], tuple(r['idx'])) not in done]
    print('dead configurations', len(recs), 'todo', len(todo), flush=True)
    t = time.time()
    nok = 0
    with open(outp, 'a') as f, Pool(procs) as P:
        for n, r in enumerate(P.imap(job, todo, chunksize=4)):
            f.write(json.dumps(r) + '\n'); f.flush()
            nok += bool(r['certified_word'])
            if n % 50 == 0 or not r['certified_word']:
                print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'],
                      ('certified tr=' + r['certified_word']['certificate']['trace']) if r['certified_word'] else 'NOT CERTIFIED',
                      flush=True)
    print('done', nok, 'certified of', len(todo), '%.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
