#!/usr/bin/env python3
"""EXACT certificate that no Bob POVM (G = I, maximally entangled state)
excludes two of the seven words in clique_result.json, hence at least 7 Bob
settings are needed and the all-POVM fractional cover is >= 7.

For each pair {w, w'}: eligible generators = special lines s (exact Z[omega]
vectors) orthogonal to a ray of w and a ray of w', plus PSD operators on a^perp
for every common ray a.  Farkas: a Hermitian Y with <s|Y|s> >= 0 for every
eligible s, V_a^dag Y V_a >= 0 (V_a an exact basis of a^perp) and Tr Y < 0
proves I is not in the cone.  Y is found numerically (feas.certificate),
rounded to Q(omega), and every inequality is checked in exact rational
arithmetic.  Output: exact_clique_cert.json.
"""
import itertools
import json
import os
from fractions import Fraction as Fr

import numpy as np

import geom as g
import feas
from exact_cover import mul, conj, ip, ZERO

SQ3 = np.sqrt(3.0)


def to_qw(z, den=10 ** 9):
    """complex -> (p, q) rationals with z ~ p + q*omega."""
    q = Fr(round(2 * z.imag / SQ3 * den), den)
    p = Fr(round(z.real * den), den) + q / 2
    return (p, q)


def qmul(x, y):
    a, b = x; c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def qconj(x):
    a, b = x
    return (a - b, -b)


def qadd(x, y): return (x[0] + y[0], x[1] + y[1])


def herm_exact(Y):
    E = [[None] * 3 for _ in range(3)]
    for i in range(3):
        E[i][i] = (Fr(round(Y[i, i].real * 10 ** 9), 10 ** 9), Fr(0))
        for j in range(i + 1, 3):
            E[i][j] = to_qw(Y[i, j])
            E[j][i] = qconj(E[i][j])
    return E


def quad(E, s):
    """<s|E|s> for exact Z[omega] vector s (as Fractions)."""
    tot = (Fr(0), Fr(0))
    for i in range(3):
        for j in range(3):
            term = qmul(qmul(qconj((Fr(s[i][0]), Fr(s[i][1]))), E[i][j]), (Fr(s[j][0]), Fr(s[j][1])))
            tot = qadd(tot, term)
    assert tot[1] == 0
    return tot[0]


def form(E, u, v):
    tot = (Fr(0), Fr(0))
    for i in range(3):
        for j in range(3):
            tot = qadd(tot, qmul(qmul(qconj((Fr(u[i][0]), Fr(u[i][1]))), E[i][j]), (Fr(v[j][0]), Fr(v[j][1]))))
    return tot


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    cl = json.load(open(os.path.join(here, 'clique_result.json')))['clique']
    out = {'words': [g.WORDS[w] for w in cl], 'pairs': []}
    allok = True
    for u, v in itertools.combinations(cl, 2):
        t, Y, Ls, Ps = feas.certificate([u, v])
        E = herm_exact(Y)
        trace = E[0][0][0] + E[1][1][0] + E[2][2][0]
        line_vals = [quad(E, g.LINES[k]) for k in Ls]
        plane_ok = []
        for p in Ps:
            a1, a2 = g.perp_basis_exact(g.RAYS[p])
            m11, m22 = quad(E, a1), quad(E, a2)
            m12 = form(E, a1, a2)
            det = m11 * m22 - (qmul(m12, qconj(m12))[0])
            assert qmul(m12, qconj(m12))[1] == 0
            plane_ok.append(m11 >= 0 and m22 >= 0 and det >= 0)
        ok = trace < 0 and all(x >= 0 for x in line_vals) and all(plane_ok)
        allok &= ok
        out['pairs'].append({'pair': [g.WORDS[u], g.WORDS[v]], 'num_margin_t': t, 'n_lines': len(Ls),
                             'common_rays': [g.SLOTS[p] for p in Ps], 'trace_Y': str(trace),
                             'min_line_value': str(min(line_vals)) if line_vals else None,
                             'planes_psd': plane_ok, 'certified': ok,
                             'Y_exact_Qomega': [[[str(E[i][j][0]), str(E[i][j][1])] for j in range(3)] for i in range(3)]})
        print(g.WORDS[u], g.WORDS[v], 'margin %.4g' % t, 'lines', len(Ls), 'common rays', len(Ps), 'certified', ok, flush=True)
    out['all_21_pairs_certified'] = allok
    json.dump(out, open(os.path.join(here, 'exact_clique_cert.json'), 'w'), indent=1)
    print('ALL 21 PAIRS CERTIFIED EXACTLY:', allok)


if __name__ == '__main__':
    main()
