#!/usr/bin/env python3
"""Consistency and negative-control checks for claim C2 (audit, independent code).

A. Structure of each certified dead word: number of distinct rays and their
   exact orthogonality pattern.  Words with a single distinct ray, or with two
   distinct NON-orthogonal rays, are unexcludable by an elementary argument
   (compress I = X_1 + X_2 to span(r1, r2)); everything else relies on H.
B. Consistency with the search's projective masks: no non-free candidate
   projective Bob basis (evaluator kinds ii / iii / iv, all realizable bases)
   may exclude a certified dead word.  A hit would contradict the certificate.
C. Negative control: for configurations that are reported to HAVE a finite
   realizable projective Bob cover (so every word is excludable), the same
   pipeline "dual SDP with margin -> round to rationals -> exact check" must
   certify NO word.  We run it on every word of those configurations.
"""
import itertools
import json
import os
import sys
import time
import warnings
from fractions import Fraction as F

import numpy as np

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_c2_exact as V   # noqa: E402
sys.path.insert(0, os.path.join(V.ROOT, 'search'))


def distinct_rays(K, rays, bases, idx, word):
    out = []
    for x, b in enumerate(idx):
        a = rays[bases[b][word[x]]]
        if not any(K.parallel(a, r) for r in out):
            out.append(a)
    return out


def classify(K, dr):
    if len(dr) == 1:
        return 'one-ray'
    if len(dr) == 2:
        return 'two-rays-orthogonal' if K.is_zero(K.inner(dr[0], dr[1])) else 'two-rays-nonorthogonal'
    return '%d-rays' % len(dr)


def dual_numeric(rays_c, margin=2e-3):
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
        return None, None
    if p.status not in ('optimal', 'optimal_inaccurate'):
        return None, p.value
    return H.value, p.value


def round_H(lib, Hn, DEN=10 ** 6):
    """Round to x + y sqrt(-d) with rational x, y (my representation)."""
    d = 3 if lib == 'e57' else 1
    H = [[None] * 3 for _ in range(3)]
    for i in range(3):
        H[i][i] = (F(round(Hn[i, i].real * DEN), DEN), F(0))
        for j in range(i + 1, 3):
            z = Hn[i, j]
            H[i][j] = (F(round(z.real * DEN), DEN), F(round(z.imag / np.sqrt(d) * DEN), DEN))
            H[j][i] = (H[i][j][0], -H[i][j][1])
    return H


def exact_check_H(K, rays, bases, idx, word, H):
    tr = H[0][0][0] + H[1][1][0] + H[2][2][0]
    if not tr < 0:
        return False
    I3 = [[K.one if i == j else K.zero for j in range(3)] for i in range(3)]
    for x, b in enumerate(idx):
        a = rays[bases[b][word[x]]]
        na = K.inner(a, a)
        Q = [[K.sub(K.mul(na, I3[i][j]), K.mul(a[i], K.conj(a[j]))) for j in range(3)] for i in range(3)]
        M = K.matmul(K.matmul(Q, H), Q)
        ok, _ = V.psd_all_minors(K, M)
        if not ok:
            return False
    return True


def main():
    t0 = time.time()
    libs = {lib: V.exact_library(lib) for lib in ('e57', 'gauss2', 'real2')}
    out = {}
    # ------------------------------------------------------------ A + B
    six = json.load(open(os.path.join(V.SURV, 'exact_dead_words.json')))
    recs = [json.loads(l) for l in open(os.path.join(V.SURV, 'exact_dead5.jsonl')) if l.strip()]
    items = [('e57', e['idx'], e['certified_word']['word'], 'six') for e in six]
    items += [(r['lib'], r['idx'], r['certified_word']['word'], 'five') for r in recs]
    import library_sweep as LS
    from evaluator import Config
    from collections import Counter
    cls = Counter()
    cls_by = Counter()
    contradictions = []
    cur = None
    for n, (lib, idx, word, kind) in enumerate(items):
        K, rays, bases = libs[lib]
        dr = distinct_rays(K, rays, bases, idx, word)
        c = classify(K, dr)
        cls[c] += 1
        cls_by[(kind, lib, c)] += 1
        if cur != lib:
            LS.init(lib); cur = lib
        C = Config([[LS.RAYS[i] for i in LS.BASES[b]] for b in idx])
        bit = C.words.index(tuple(word))
        ms = C.candidate_masks(include_free=False)
        hits = [(k, ) for m, (k, v) in ms.items() if (m >> bit) & 1]
        if hits:
            contradictions.append({'lib': lib, 'idx': idx, 'word': word, 'kinds': [h[0] for h in hits]})
        if n % 300 == 0:
            print('AB', n, lib, idx, c, 'contradictions so far', len(contradictions),
                  '%.0fs' % (time.time() - t0), flush=True)
    out['A_word_structure'] = dict(cls)
    out['A_word_structure_by'] = {'%s/%s/%s' % k: v for k, v in sorted(cls_by.items())}
    out['B_nonfree_projective_mask_contradictions'] = contradictions
    print('A', dict(cls), flush=True)
    print('B contradictions', len(contradictions), flush=True)
    json.dump(out, open(os.path.join(HERE, 'verify_c2_controls_result.json'), 'w'), indent=1)

    # ------------------------------------------------------------ C
    controls = [('e57', [0, 10, 13, 18, 21])]
    for r in (json.loads(l) for l in open(os.path.join(V.SURV, 'e57_six.jsonl')) if l.strip()):
        if r.get('min_real') is not None and r['min_real'] <= 9:
            controls.append(('e57', r['idx']))
    ctl = []
    for lib, idx in controls:
        K, rays, bases = libs[lib]
        LS.init(lib)
        nw = 0; ncert = 0; nprimal_infeasible = 0
        for word in itertools.product(range(3), repeat=len(idx)):
            rays_c = [LS.RAYS[LS.BASES[b][word[x]]] for x, b in enumerate(idx)]
            Hn, val = dual_numeric(rays_c)
            nw += 1
            if Hn is None:
                continue
            if val is not None and val < -1e-6:
                nprimal_infeasible += 1
                H = round_H(lib, Hn)
                if exact_check_H(K, rays, bases, idx, list(word), H):
                    ncert += 1
        ctl.append({'lib': lib, 'idx': idx, 'words': nw, 'dual_negative_numerically': nprimal_infeasible,
                    'exactly_certified_dead_words': ncert})
        print('C', ctl[-1], '%.0fs' % (time.time() - t0), flush=True)
        out['C_negative_controls'] = ctl
        json.dump(out, open(os.path.join(HERE, 'verify_c2_controls_result.json'), 'w'), indent=1)
    print('done %.0fs' % (time.time() - t0))


if __name__ == '__main__':
    main()
