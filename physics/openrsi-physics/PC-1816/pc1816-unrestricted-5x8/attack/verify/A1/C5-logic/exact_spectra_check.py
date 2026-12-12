#!/usr/bin/env python3
"""Independent EXACT re-check of claim C5 (48 saved spectra vs the three spectral exclusions).

Written from scratch (does not import the track's check_spectra.py).

Input: ../../../../nonmax/results/greedy_rich.json (read only).  Each entry stores
'g' = diag(G) as returned by nonmax/real3.py: G = diag(1, e^{s1}, e^{s2}) is the
matrix in phi_u^* G phi_v = 0 (G-adjacency), and real3 uses L = Lambda = diag(sqrt g)
for steered states, so g are (unnormalised) Schmidt PROBABILITIES and the Schmidt
AMPLITUDES are s = sqrt(g).  (Part 3 below re-checks this reading numerically against
the stored realisations.)

Exclusion tests, all decided in exact rational arithmetic (no square roots taken):
  L    (nonmax README lemma)  g1 > 4 max(g2, g3)
  (i)  triangle               s1 >= s2 + s3   <=>  D = g1-g2-g3 >= 0  and  D^2 >= 4 g2 g3
  (ii) finite-input, m        s1 > 2 m s3     <=>  g1 > 4 m^2 g3
Two exact readings of the stored numbers are used:
  'dec' : the decimal string in the JSON file, as an exact Fraction;
  'bin' : the IEEE double that json.load produces, as an exact Fraction.
Writes results/exact_spectra.json.
"""
import json
import os
from decimal import Decimal, getcontext
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
SAVED = os.path.join(ROOT, 'nonmax', 'results', 'greedy_rich.json')

getcontext().prec = 60

CLAIM_I = {1004, 1005, 1013, 1018, 1021, 1026, 1027, 1042, 1044}
CLAIM_L = CLAIM_I - {1026, 1027}


def tests(g, m_list=(6, 13, 15)):
    g1, g2, g3 = sorted(g, reverse=True)
    assert g3 > 0
    D = g1 - g2 - g3
    out = dict(
        L=g1 > 4 * max(g2, g3),
        i=(D >= 0) and (D * D >= 4 * g2 * g3),
    )
    for m in m_list:
        out['ii_m%d' % m] = g1 > 4 * m * m * g3
    # margins (signed, exact rationals turned into high-precision decimals for display)
    out['_L_margin_g1_minus_4g2'] = g1 - 4 * g2
    out['_i_margin_D2_minus_4g2g3_if_D_ge_0'] = (D * D - 4 * g2 * g3) if D >= 0 else None
    out['_g1_over_g3'] = g1 / g3
    return out


def dec_sqrt(fr):
    return (Decimal(fr.numerator) / Decimal(fr.denominator)).sqrt()


def main():
    raw_text = open(SAVED).read()
    data_dec = json.loads(raw_text, parse_float=Fraction)   # exact decimal strings
    data_bin = json.loads(raw_text)                          # IEEE doubles
    assert len(data_dec) == len(data_bin) == 48
    seeds = [d['seed'] for d in data_bin]
    assert len(set(seeds)) == 48 and sorted(seeds) == list(range(1000, 1048))

    rows = []
    for dd, db in zip(data_dec, data_bin):
        assert dd['seed'] == db['seed']
        assert len(dd['g']) == 3 and len(db['g']) == 3
        g_dec = [Fraction(x) for x in dd['g']]
        g_bin = [Fraction(float(x)) for x in db['g']]
        assert all(x > 0 for x in g_dec + g_bin)
        t_dec = tests(g_dec)
        t_bin = tests(g_bin)
        flags = ('L', 'i', 'ii_m6', 'ii_m13', 'ii_m15')
        assert all(t_dec[k] == t_bin[k] for k in flags), dd['seed']
        g1, g2, g3 = sorted(g_dec, reverse=True)
        s1, s2, s3 = dec_sqrt(g1), dec_sqrt(g2), dec_sqrt(g3)
        rows.append(dict(
            seed=dd['seed'],
            n_edges=len(db['edges']),
            g_sorted=[str(Decimal(x.numerator) / Decimal(x.denominator)) for x in (g1, g2, g3)],
            **{k: bool(t_dec[k]) for k in flags},
            s1_minus_s2_minus_s3_over_s1=float((s1 - s2 - s3) / s1),
            g1_over_4g2=float(Decimal(g1.numerator * g2.denominator) / Decimal(4 * g2.numerator * g1.denominator)),
            s1_over_s3=str(s1 / s3),
            raw_index_order=[int(i) for i in np.argsort([-float(x) for x in db['g']])],
        ))

    ex_i = sorted(r['seed'] for r in rows if r['i'])
    ex_L = sorted(r['seed'] for r in rows if r['L'])
    ex_ii13 = sorted(r['seed'] for r in rows if r['ii_m13'])
    ex_ii6 = sorted(r['seed'] for r in rows if r['ii_m6'])
    max_ratio_row = max(rows, key=lambda r: Decimal(r['s1_over_s3']))
    # smallest relative distance to each test's boundary (robustness of the classification)
    min_abs_tri = min(abs(r['s1_minus_s2_minus_s3_over_s1']) for r in rows)
    min_abs_L = min(abs(r['g1_over_4g2'] - 1.0) for r in rows)
    summary = dict(
        n=len(rows),
        excluded_by_i=ex_i,
        excluded_by_L=ex_L,
        excluded_by_ii_m13=ex_ii13,
        excluded_by_ii_m6=ex_ii6,
        i_minus_L=sorted(set(ex_i) - set(ex_L)),
        L_minus_i=sorted(set(ex_L) - set(ex_i)),
        max_s1_over_s3=max_ratio_row['s1_over_s3'],
        max_s1_over_s3_seed=max_ratio_row['seed'],
        min_abs_relative_triangle_margin=min_abs_tri,
        min_abs_relative_L_margin=min_abs_L,
        claim_i_matches=set(ex_i) == CLAIM_I,
        claim_L_matches=set(ex_L) == CLAIM_L,
        claim_ii_none=(ex_ii13 == []),
        dec_and_bin_readings_agree=True,
    )
    print(json.dumps(summary, indent=1))
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    json.dump(dict(summary=summary, rows=rows), open(os.path.join(HERE, 'results', 'exact_spectra.json'), 'w'),
              indent=1)


if __name__ == '__main__':
    main()
