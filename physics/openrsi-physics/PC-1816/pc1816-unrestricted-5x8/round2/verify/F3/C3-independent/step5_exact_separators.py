#!/usr/bin/env python3
"""Step 5 (lower bound, exact upgrade of step 2): re-run the step-2 DFS on the
track's dual (30 words, numerators over 18) and, for every generator set E
declared infeasible, round the shifted separator Z' to a Hermitian matrix with
entries in Q(w) (w = exp(2 pi i/3)), then verify EXACTLY with rational
arithmetic:  tr Z < 0;  v^H Z v > 0 (in Q) for every special line in E
(lines exact in Z[w], incidences checked exactly in step 3);  B_a^H Z B_a
positive definite for every plane a^perp in E (B_a: two exact Z[w] vectors
spanning a^perp; 2x2 test: diagonal > 0 and det > 0).
Any E whose rounded separator fails the exact test counts as FEASIBLE
(conservative), so the final verdict 'no violations' is an exact proof that
mu(T) <= 1 for every T excludable by one Bob POVM at G = I.
Label: exact (separators found numerically, verified in exact arithmetic)."""
import json, sys, time, os
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c3lib as L
from step3_exact_cover import Qw, exact_rays, cross_conj, herm_inner

SQ3 = 3 ** 0.5


def to_qw(z, den):
    # z = p + q w, w = -1/2 + i sqrt3/2  ->  q = 2 Im z / sqrt3, p = Re z + q/2
    q = Fr(2 * z.imag / SQ3).limit_denominator(den)
    p = Fr(z.real + float(q) / 2).limit_denominator(den)
    return Qw(p, q)


def herm_qw(Z, den):
    M = [[None] * 3 for _ in range(3)]
    for i in range(3):
        M[i][i] = Qw(Fr(Z[i, i].real).limit_denominator(den), 0)
        for j in range(i + 1, 3):
            M[i][j] = to_qw(Z[i, j], den)
            M[j][i] = M[i][j].conj()
    return M


def quad(Mz, u, v):        # u^H Z v
    s = Qw(0)
    for i in range(3):
        for j in range(3):
            s = s + u[i].conj() * Mz[i][j] * v[j]
    return s


if __name__ == '__main__':
    t0 = time.time()
    g = L.Geometry()
    R = exact_rays()
    EL = [cross_conj(R[g.incid[j][0]], R[g.incid[j][1]]) for j in range(g.nl)]
    E3 = [[Qw(1 if i == k else 0) for i in range(3)] for k in range(3)]
    PB = []
    for s in range(18):
        cands = [cross_conj(R[s], E3[k]) for k in range(3)]
        cands = [c for c in cands if not all(x.iszero() for x in c)]
        b1 = cands[0]
        b2 = None
        for c in cands[1:]:
            # independence: cross product nonzero
            cr = cross_conj(b1, c)
            if not all(x.iszero() for x in cr):
                b2 = c
                break
        assert b2 is not None
        assert herm_inner(R[s], b1).iszero() and herm_inner(R[s], b2).iszero()
        PB.append((b1, b2))
    cert = json.load(open(os.path.join(L.FAM, 'data', 't1_exact_cert.json')))
    num = {int(k): int(v) for k, v in cert['mu_numerators_over_18'].items()}
    assert sum(num.values()) == 216 and all(v > 0 for v in num.values())
    words = sorted(num, key=lambda i: (-num[i], i))
    cache = {}
    st = {'sdp': 0, 'exact_certified': 0, 'empty_E': 0, 'float_ok_exact_fail': 0, 'not_certified': 0,
          'min_exact_trace_margin': None, 'min_exact_line_value': None}

    def exact_check(E, th, d):
        Z = L.Z_of(th); Z = (Z + Z.conj().T) / 2
        ok, marg, info = g.verify_separator(E, th)
        if not ok:
            return False
        Zp = Z + info['eps'] * np.eye(3)
        for den in (10 ** 4, 10 ** 6, 10 ** 8):
            Mz = herm_qw(Zp, den)
            tr = Mz[0][0] + Mz[1][1] + Mz[2][2]
            if not (tr.b == 0 and tr.a < 0):
                continue
            good = True
            minline = None
            for q in range(g.ng):
                if not (E >> q) & 1:
                    continue
                if q < g.nl:
                    v = EL[q]
                    val = quad(Mz, v, v)
                    if not (val.b == 0 and val.a > 0):
                        good = False; break
                    nv = herm_inner(v, v).a
                    r = val.a / nv
                    minline = r if minline is None else min(minline, r)
                else:
                    b1, b2 = PB[q - g.nl]
                    m00, m11, m01 = quad(Mz, b1, b1), quad(Mz, b2, b2), quad(Mz, b1, b2)
                    if not (m00.b == 0 and m11.b == 0 and m00.a > 0 and m11.a > 0):
                        good = False; break
                    det = m00 * m11 - m01 * m01.conj()
                    if not (det.b == 0 and det.a > 0):
                        good = False; break
            if good:
                tm = -tr.a
                st['min_exact_trace_margin'] = float(tm) if st['min_exact_trace_margin'] is None else min(st['min_exact_trace_margin'], float(tm))
                if minline is not None:
                    st['min_exact_line_value'] = float(minline) if st['min_exact_line_value'] is None else min(st['min_exact_line_value'], float(minline))
                return True
        st['float_ok_exact_fail'] += 1
        return False

    def infeasible(E):
        if E in cache:
            return cache[E]
        if E == 0:
            st['empty_E'] += 1
            cache[E] = True
            return True
        st['sdp'] += 1
        d, th = g.separator(E)
        res = False
        if d is not None and d > 1e-7:
            res = exact_check(E, th, d)
        if res:
            st['exact_certified'] += 1
        else:
            st['not_certified'] += 1
        cache[E] = res
        return res

    viol = []
    nodes = [0]

    def rec(start, T, n, E):
        nodes[0] += 1
        for q in range(start, len(words)):
            w = words[q]
            E2 = E & g.gen_of_word[w]
            if infeasible(E2):
                continue
            n2 = n + num[w]
            T2 = T + [w]
            if n2 >= 19:
                viol.append({'T': T2, 'numerator': n2})
                continue
            rest = sum(num[w2] for w2 in words[q + 1:] if E2 & g.gen_of_word[w2])
            if n2 + rest >= 19:
                rec(q + 1, T2, n2, E2)

    rec(0, [], 0, (1 << g.ng) - 1)
    out = {'violations': viol, 'nodes': nodes[0], 'stats': st,
           'conclusion': ('every word set excludable by one Bob POVM at G=I has mu <= 1; sum mu = 12 '
                          '=> fractional cover >= 12 (exact)') if not viol else 'violations / uncertified heavy sets',
           'time': round(time.time() - t0, 1)}
    print(json.dumps(out, indent=1))
    json.dump(out, open('step5_exact_separators.json', 'w'), indent=1)
