#!/usr/bin/env python3
"""Analyse the independent W_A distance results (wa_dist_p*.jsonl):
  * classification by distance (meets / does not meet / borderline),
  * for every meeting set: generator types (exact, from the Eisenstein data),
    real dimension of the span of the generator matrices (exact rank over Q),
    and an EXACT rational certificate that I/3 lies in cone(elig T)
    (LP support from HiGHS, then an exact rational solve and sign check),
  * the largest closed set (>= 600 words) whose generators span C^3, i.e. that a
    single Bob setting excludes at SOME positive-definite G (full Schmidt rank),
    to test the wording 'at any state'.
Writes analyze_meeting.json."""
import glob
import json
import os
from fractions import Fraction

import numpy as np
import sympy as sp
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
D = np.load(os.path.join(HERE, 'cfg_exact.npz'))
LE = D['line_exact']            # nl x 3 x 2 (a + b w)
NL = len(LE)
INC, SETS = D['line_inc'], D['line_settings']
R = np.load(os.path.join(HERE, 'closed_reps_600.npz'))
Es, sizes, stab = R['E'], R['sizes'], R['stab']


def eis_mul(x, y):
    a, b = x; c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def eis_conj(x):
    return (x[0] - x[1], -x[1])


def rat_coords(u):
    """Rational coordinates of u u^dagger / |u|^2: 3 diagonal entries, 3 real parts
    and 3 imaginary parts divided by sqrt(3) of the upper off-diagonal entries.
    (a + b w = (a - b/2) + i sqrt(3) b/2.)"""
    u = [tuple(int(t) for t in z) for z in u]
    n2 = sum(eis_mul(z, eis_conj(z))[0] - Fraction(eis_mul(z, eis_conj(z))[1], 2) for z in u)
    out = []
    for i in range(3):
        z = eis_mul(u[i], eis_conj(u[i]))
        out.append(Fraction(z[0]) - Fraction(z[1], 2))
    re, im = [], []
    for i, j in [(0, 1), (0, 2), (1, 2)]:
        z = eis_mul(u[i], eis_conj(u[j]))
        re.append(Fraction(z[0]) - Fraction(z[1], 2))
        im.append(Fraction(z[1], 2))
    return [c / n2 for c in out + re + im]


def line_type(g):
    u = [tuple(int(t) for t in z) for z in LE[g]]
    zeros = sum(1 for z in u if z == (0, 0))
    if zeros == 2:
        k = [i for i, z in enumerate(u) if z != (0, 0)][0]
        name = 'e%d' % (k + 1)
    elif zeros == 1:
        name = 'coordplane-inc%d' % INC[g]
    else:
        name = 'generic-inc%d' % INC[g]
    return name, zeros


def main():
    recs = []
    for f in sorted(glob.glob(os.path.join(HERE, 'wa_dist_p*.jsonl'))):
        recs += [json.loads(l) for l in open(f)]
    recs.sort(key=lambda r: r['k'])
    n = len(recs)
    meets = [r for r in recs if r['dist'] < 1e-6]
    nomeet = [r for r in recs if r['dist'] > 1e-3]
    border = [r for r in recs if 1e-6 <= r['dist'] <= 1e-3]
    status_counts = {}
    for r in recs:
        status_counts[r['status']] = status_counts.get(r['status'], 0) + 1
    out = {'n_records': n, 'n_meets(dist<1e-6)': len(meets), 'n_no_meet(dist>1e-3)': len(nomeet),
           'n_borderline': len(border), 'borderline': border, 'status_counts': status_counts,
           'min_dist_among_non_meeting': min(r['dist'] for r in nomeet) if nomeet else None,
           'non_meeting_sorted_smallest10': sorted([(r['dist'], r['k'], r['size'], r['status']) for r in nomeet])[:10],
           'max_dist_among_meeting': max(r['dist'] for r in meets) if meets else None}
    target = [Fraction(1, 3)] * 3 + [Fraction(0)] * 6
    mrows = []
    for r in meets:
        E = Es[r['k']]
        gl = list(np.nonzero(E)[0])
        Ls = [g for g in gl if g < NL]
        Ps = [g for g in gl if g >= NL]
        types = [line_type(g)[0] for g in Ls]
        coordplane = all(line_type(g)[1] >= 1 for g in Ls)
        vecs = [rat_coords(LE[g]) for g in Ls]
        Mq = sp.Matrix([[sp.Rational(c.numerator, c.denominator) for c in v] for v in vecs]).T   # 9 x nL
        span_dim = Mq.rank()
        cert = None
        if not Ps:
            A = np.array([[float(c) for c in v] for v in vecs]).T
            b = np.array([float(c) for c in target])
            lp = linprog(np.zeros(A.shape[1]), A_eq=A, b_eq=b, bounds=[(0, None)] * A.shape[1], method='highs-ds')
            if lp.status == 0:
                sup = [i for i in range(A.shape[1]) if lp.x[i] > 1e-9]
                As = Mq[:, sup]
                bt = sp.Matrix([sp.Rational(c.numerator, c.denominator) for c in target])
                # exact least-squares-free solve on the support (full column rank subset)
                sol = None
                try:
                    sol, params = As.gauss_jordan_solve(bt)
                    if params.shape[0] > 0:
                        sol = sol.subs({p: 0 for p in params})
                except ValueError:
                    sol = None
                if sol is not None and all(s >= 0 for s in sol) and (As * sol - bt) == sp.zeros(9, 1):
                    cert = {'support_lines': [int(Ls[i]) for i in sup], 'coeffs': [str(s) for s in sol],
                            'support_types': [types[i] for i in sup]}
        mrows.append({'k': r['k'], 'size': r['size'], 'orbit_size': int(72 // stab[r['k']]), 'dist': r['dist'],
                      'n_lines': len(Ls), 'n_planes': len(Ps), 'line_types': sorted(types),
                      'line_incidences': sorted(int(INC[g]) for g in Ls),
                      'all_lines_in_coordinate_planes': coordplane, 'span_dim_exact': int(span_dim),
                      'I3_exact_certificate': cert})
    out['meeting'] = mrows
    out['meeting_sizes'] = sorted([m['size'] for m in mrows], reverse=True)
    out['max_meeting_size'] = max(m['size'] for m in mrows) if mrows else None
    out['all_meeting_feasible_at_I3_exact'] = all(m['I3_exact_certificate'] is not None for m in mrows)
    out['all_meeting_line_only'] = all(m['n_planes'] == 0 for m in mrows)
    out['all_meeting_coordinate_plane_lines'] = all(m['all_lines_in_coordinate_planes'] for m in mrows)
    out['span_dim_range'] = [min(m['span_dim_exact'] for m in mrows), max(m['span_dim_exact'] for m in mrows)]
    out['distinct_line_types_used'] = sorted(set(t for m in mrows for t in m['line_types']))
    # wording check: largest closed set whose generator span is C^3 (cone contains a PD matrix)
    rank3 = [r for r in recs if r['rank'] == 3]
    big = sorted(rank3, key=lambda r: -r['size'])[:10]
    out['largest_rank3_closed_sets'] = [{'k': r['k'], 'size': r['size'], 'dist_to_WA': r['dist'], 'G1diag_at_closest': r['G1diag']} for r in big]
    out['n_rank3_sets_larger_than_1080'] = sum(1 for r in rank3 if r['size'] > 1080)
    json.dump(out, open(os.path.join(HERE, 'analyze_meeting.json'), 'w'), indent=1, default=str)
    s = {k: v for k, v in out.items() if k not in ('meeting',)}
    print(json.dumps(s, indent=1, default=str))
    for m in mrows:
        print(m['size'], m['orbit_size'], m['span_dim_exact'], m['n_planes'], m['line_types'],
              'I3cert' if m['I3_exact_certificate'] else 'NO-CERT')


if __name__ == '__main__':
    main()
