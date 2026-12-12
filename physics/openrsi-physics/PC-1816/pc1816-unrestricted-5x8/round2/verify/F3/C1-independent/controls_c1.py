#!/usr/bin/env python3
"""Controls for indep_verify_c1.py and a model-consistency check.

1. Mutation controls (end to end, verifier run as a subprocess):
   drop a certificate; negate a Z; break one line constraint; break one plane
   constraint; corrupt the mu total.  Each must make the verifier exit 1, and
   the line/plane mutations must fail for the intended reason.
2. Consistency (floating point, independent of the exact code path): for
   every projective Bob measurement whose three vectors are special lines /
   Alice rays / vectors conj(p x a) in a single plane, compute the set of
   words it excludes (all 729 words, numeric orthogonality) and its mu-weight.
   The certificate implies mu <= 1 for every such measurement; also report
   the maximum (1 means the dual is tight on projective measurements).
Usage: python -B controls_c1.py TRACK_CERT.json
"""
import copy
import itertools
import json
import os
import subprocess
import sys
import tempfile
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_verify_c1 as V  # noqa: E402

PY = sys.executable


def run_verifier(cert, tmpdir, tag):
    p = os.path.join(tmpdir, 'mut_%s.json' % tag)
    o = os.path.join(tmpdir, 'mut_%s_out.json' % tag)
    json.dump(cert, open(p, 'w'))
    r = subprocess.run([PY, '-B', os.path.join(HERE, 'indep_verify_c1.py'), p, o], capture_output=True, text=True)
    out = json.load(open(o)) if os.path.exists(o) else None
    return r.returncode, out, r.stdout[-400:] + r.stderr[-400:]


def main():
    track = sys.argv[1]
    base = json.load(open(track))
    S = V.main(certpath=track, return_setup=True)
    lines, planes, lmask, pmask, supp = S['lines'], S['planes'], S['lmask'], S['pmask'], S['supp']
    idx = {w: t for t, w in enumerate(supp)}
    res = {'mutations': []}
    tmpdir = tempfile.mkdtemp(prefix='c1ctl_', dir='/private/tmp/claude-501/s/047177606681/scratchpad')

    def Kmask(c):
        K = 0
        for w in c['set']:
            K |= 1 << idx[w]
        return K
    # find certificates with lines / planes in E(K)
    with_line = with_plane_only = with_plane = None
    for n, c in enumerate(base['certificates']):
        K = Kmask(c)
        Ls = [g for g, mk in enumerate(lmask) if (mk & K) == K]
        Ps = [q for q, mk in enumerate(pmask) if (mk & K) == K]
        if Ls and with_line is None:
            with_line = (n, Ls[0])
        if Ps and with_plane is None:
            with_plane = (n, Ps[0])
        if Ps and not Ls and with_plane_only is None:
            with_plane_only = (n, Ps[0])
    cases = []
    m1 = copy.deepcopy(base)
    del m1['certificates'][len(m1['certificates']) // 2]
    cases.append(('drop_middle_certificate', m1, None))
    m2 = copy.deepcopy(base)
    m2['certificates'][7]['Z'] = [[[str(-Fraction(p)), str(-Fraction(q))] for p, q in row]
                                  for row in m2['certificates'][7]['Z']]
    cases.append(('negate_Z_of_certificate_7', m2, 'trace >= 0'))

    def subtract_proj(cert, n, vec, t):
        v = np.array([V.qc(x) for x in vec])
        v = v / np.linalg.norm(v)
        P = np.outer(v, v.conj())
        Zc = cert['certificates'][n]['Z']
        for i in range(3):
            for j in range(3):
                re = Fraction(Zc[i][j][0]) - t * Fraction(round(P[i, j].real * 1000), 1000)
                im = Fraction(Zc[i][j][1]) - t * Fraction(round(P[i, j].imag * 1000), 1000)
                Zc[i][j] = [str(re), str(im)]
        # keep exact hermiticity (rounding of P is symmetric already, enforce)
        for i in range(3):
            Zc[i][i][1] = '0'
            for j in range(i + 1, 3):
                Zc[j][i] = [Zc[i][j][0], str(-Fraction(Zc[i][j][1]))]
    if with_line:
        n, g = with_line
        m3 = copy.deepcopy(base)
        subtract_proj(m3, n, lines[g], 500)
        cases.append(('break_line_%d_in_certificate_%d' % (g, n), m3, 'line negative'))
    pick = with_plane_only or with_plane
    if pick:
        n, q = pick
        a = planes[q]
        # a vector in a^perp: conj(a x e_k) for a k giving a nonzero vector
        for k in range(3):
            ek = [V.zeta12x2(0) if i == k else V.ZERO for i in range(3)]
            u = V.vconj(V.cross(a, ek))
            if not V.is_zero_vec(u):
                break
        m4 = copy.deepcopy(base)
        subtract_proj(m4, n, u, 500)
        cases.append(('break_plane_%d_in_certificate_%d%s' % (q, n, '' if with_plane_only else '_(E has lines too)'),
                      m4, 'plane not PSD' if with_plane_only else None))
    m5 = copy.deepcopy(base)
    k0 = sorted(m5['mu_numerators_over_18'])[0]
    m5['mu_numerators_over_18'][k0] += 1
    cases.append(('mu_total_217', m5, None))
    for tag, cert, reason in cases:
        rc, out, tail = run_verifier(cert, tmpdir, tag)
        why = out['failures_sample'][0][0] if (out and out.get('failures_sample')) else None
        rejected = rc != 0
        reason_ok = (reason is None) or (why == reason)
        res['mutations'].append({'mutation': tag, 'rejected': rejected, 'first_failure_reason': why,
                                 'expected_reason': reason, 'reason_ok': reason_ok})
        print(tag, 'rejected' if rejected else 'NOT REJECTED', why, flush=True)
    res['all_mutations_rejected'] = all(x['rejected'] and x['reason_ok'] for x in res['mutations'])
    # ---------------------------------------------------------- consistency with projective measurements
    words = list(itertools.product(range(3), repeat=6))
    mu = {int(k): Fraction(v, 18) for k, v in base['mu_numerators_over_18'].items()}
    Rn = [np.array([V.qc(x) for x in a]) for a in S['R']]
    Rn = [a / np.linalg.norm(a) for a in Rn]
    Ln = [np.array([V.qc(x) for x in p]) for p in lines]
    Ln = [p / np.linalg.norm(p) for p in Ln]
    # orthogonality matrix: ray index (3x+o) vs vector
    WR = np.array([[3 * x + o for x, o in enumerate(wd)] for wd in words])   # 729 x 6

    def hitset(v):
        orth = np.array([abs(np.vdot(a, v)) < 1e-9 for a in Rn])
        return orth[WR].any(axis=1)                                         # bool 729
    cand = [('line', i, p) for i, p in enumerate(Ln)]
    # vectors in one plane a^perp orthogonal to a special line p: conj(p x a)
    extra = []
    for i, p in enumerate(Ln):
        for j, a in enumerate(Rn):
            q = np.conj(np.cross(p, a))
            if np.linalg.norm(q) > 1e-9:
                extra.append(('perp', (i, j), q / np.linalg.norm(q)))
    allv = cand + extra
    nbases = 0
    best = Fraction(0)
    best_info = None
    viol = []
    seen = set()
    for i, (k1, l1, p) in enumerate(cand):          # first vector: a special line
        for (k2, l2, q) in allv:
            if abs(np.vdot(p, q)) > 1e-9:
                continue
            r = np.conj(np.cross(p, q))
            r = r / np.linalg.norm(r)
            key = tuple(sorted([tuple(np.round(np.abs(v) * 1e6).astype(int)) + tuple(np.round(np.angle(v * np.conj(v[np.argmax(np.abs(v))])) * 1e6).astype(int)) for v in (p, q, r)]))
            if key in seen:
                continue
            seen.add(key)
            nbases += 1
            T = hitset(p) & hitset(q) & hitset(r)
            wt = sum((mu.get(w, 0) for w in np.nonzero(T)[0]), Fraction(0))
            if wt > best:
                best, best_info = wt, (k1, l1, k2, str(l2), int(T.sum()))
            if wt > 1:
                viol.append((k1, l1, k2, str(l2), str(wt)))
    res['projective_bases_tested'] = nbases
    res['max_mu_weight_excluded_by_projective'] = str(best)
    res['max_info(line idx, second vector, |T| over 729 words)'] = best_info
    res['violations_mu_gt_1'] = viol[:20]
    res['n_violations'] = len(viol)
    print(json.dumps(res, indent=1))
    json.dump(res, open(os.path.join(HERE, 'controls_c1.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
