#!/usr/bin/env python3
"""Independent re-check of claim C5 (track A1) on nonmax/results/greedy_rich.json.

Written from scratch; does not import or run the track's check_spectra.py.

For every saved configuration the stored list g is the diagonal of
G = diag(1, e^{s1}, e^{s2}) used by nonmax/real3.py, where the code uses
Lambda = diag(sqrt(g)) as the Schmidt-amplitude matrix (G = Lambda^2).
So the Schmidt amplitudes are proportional to sqrt(g); all tests below are
homogeneous, so the normalisation is irrelevant.  We sort g descending:
g1 >= g2 >= g3, amplitudes s_i = sqrt(g_i).

Exact tests (rational arithmetic on the stored numbers, no square roots):
  (i)   excluded  <=>  s1 >= s2 + s3
                  <=>  a := g1 - g2 - g3 >= 0  and  a^2 >= 4 g2 g3
  older lemma (nonmax README 4.4): excluded <=> g1 > 4 max(g2, g3) = 4 g2
  (ii)  with m:   excluded  <=>  s1 > 2 m s3  <=>  g1 > 4 m^2 g3

"Stored numbers" is evaluated two ways:
  dec : the exact rational value of the decimal string written in the JSON
  bin : the exact rational value of the IEEE double that string parses to
Both must give the same verdicts for the claim to be robust.

High-precision decimals (60 digits) are used only for reporting ratios and
margins, never for the verdicts.
"""
import json
import sys
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path

getcontext().prec = 60

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]          # .../pc1816-unrestricted-5x8
SRC = ROOT / 'nonmax' / 'results' / 'greedy_rich.json'

CLAIM_I = {1004, 1005, 1013, 1018, 1021, 1026, 1027, 1042, 1044}
CLAIM_OLD = CLAIM_I - {1026, 1027}
CLAIM_M = 13
CLAIM_MAX_RATIO = Decimal('11.97')


def dsqrt(q: Fraction) -> Decimal:
    return (Decimal(q.numerator) / Decimal(q.denominator)).sqrt()


def dec(q: Fraction) -> Decimal:
    return Decimal(q.numerator) / Decimal(q.denominator)


def verdicts(g, m):
    g1, g2, g3 = sorted(g, reverse=True)
    assert g1 >= g2 >= g3 >= 0
    a = g1 - g2 - g3
    tri_excl = (a >= 0) and (a * a >= 4 * g2 * g3)
    tri_equal = (a >= 0) and (a * a == 4 * g2 * g3)
    old_excl = g1 > 4 * max(g2, g3)
    old_equal = g1 == 4 * max(g2, g3)
    ii_excl = g1 > 4 * m * m * g3
    return dict(g_sorted=(g1, g2, g3), tri_excl=tri_excl, tri_equal=tri_equal,
                old_excl=old_excl, old_equal=old_equal, ii_excl=ii_excl)


def main():
    raw = SRC.read_text()
    # exact decimal-string parse and binary-double parse of the same file
    data_dec = json.loads(raw, parse_float=Fraction)
    data_bin = json.loads(raw)
    assert len(data_dec) == len(data_bin)
    n = len(data_dec)
    seeds = [r['seed'] for r in data_dec]
    assert len(set(seeds)) == n, 'duplicate seeds'

    rows = []
    for rd, rb in zip(data_dec, data_bin):
        assert rd['seed'] == rb['seed']
        gd = [Fraction(x) for x in rd['g']]
        gb = [Fraction(float(x)) for x in rb['g']]   # exact value of the double
        assert len(gd) == 3 and all(x > 0 for x in gd), (rd['seed'], gd)
        vd = verdicts(gd, CLAIM_M)
        vb = verdicts(gb, CLAIM_M)
        for key in ('tri_excl', 'old_excl', 'ii_excl', 'tri_equal', 'old_equal'):
            assert vd[key] == vb[key], (rd['seed'], key)
        g1, g2, g3 = vd['g_sorted']
        s1, s2, s3 = dsqrt(g1), dsqrt(g2), dsqrt(g3)
        rows.append(dict(
            seed=rd['seed'],
            g_stored=[str(x) for x in rb['g']],
            s_sorted_normalized=[str(+(s / s1)) for s in (s1, s2, s3)],
            tri_excluded=vd['tri_excl'], tri_boundary_equality=vd['tri_equal'],
            tri_ratio_s2_plus_s3_over_s1=str(+((s2 + s3) / s1)),
            old_excluded=vd['old_excl'], old_boundary_equality=vd['old_equal'],
            old_ratio_g1_over_4g2=str(+(dec(g1) / (4 * dec(g2)))),
            ii_m13_excluded=vd['ii_excl'],
            s1_over_s3=str(+(s1 / s3)),
            gmax_over_gmin=str(+(dec(g1) / dec(g3))),
            g1_over_g2=str(+(dec(g1) / dec(g2))),
            # (ii) excludes this spectrum exactly for m < s1/(2 s3)
            ii_excludes_iff_m_below=str(+(s1 / (2 * s3))),
        ))

    rows.sort(key=lambda r: r['seed'])
    tri = {r['seed'] for r in rows if r['tri_excluded']}
    old = {r['seed'] for r in rows if r['old_excluded']}
    ii13 = {r['seed'] for r in rows if r['ii_m13_excluded']}
    eq = [r['seed'] for r in rows if r['tri_boundary_equality'] or r['old_boundary_equality']]
    max_row = max(rows, key=lambda r: Decimal(r['s1_over_s3']))
    max_ratio = Decimal(max_row['s1_over_s3'])

    # smallest relative distance to each decision boundary
    def tri_margin(r):
        return abs(Decimal(r['tri_ratio_s2_plus_s3_over_s1']) - 1)

    def old_margin(r):
        return abs(Decimal(r['old_ratio_g1_over_4g2']) - 1)

    tri_close = min(rows, key=tri_margin)
    old_close = min(rows, key=old_margin)

    # (ii) for every m from 1 to 30: which spectra does it exclude?
    g_by_seed = {rd['seed']: [Fraction(x) for x in rd['g']] for rd in data_dec}
    ii_by_m = {}
    for m in range(1, 31):
        ii_by_m[m] = sorted(sd for sd, g in g_by_seed.items() if verdicts(g, m)['ii_excl'])

    summary = dict(
        source=str(SRC),
        n_entries=n,
        seeds_min=min(seeds), seeds_max=max(seeds),
        tri_excluded=sorted(tri),
        old_excluded=sorted(old),
        ii_m13_excluded=sorted(ii13),
        boundary_equalities=eq,
        max_s1_over_s3=str(max_ratio), max_s1_over_s3_seed=max_row['seed'],
        closest_to_tri_boundary=dict(seed=tri_close['seed'],
                                     s2_plus_s3_over_s1=tri_close['tri_ratio_s2_plus_s3_over_s1']),
        closest_to_old_boundary=dict(seed=old_close['seed'],
                                     g1_over_4g2=old_close['old_ratio_g1_over_4g2']),
        ii_excluded_by_m={str(k): v for k, v in ii_by_m.items()},
        n_gmax_over_gmin_below_4=sum(Decimal(r['gmax_over_gmin']) < 4 for r in rows),
        n_g1_over_g2_below_4=sum(Decimal(r['g1_over_g2']) < 4 for r in rows),
        checks=dict(
            n_is_48=(n == 48),
            seeds_are_1000_to_1047=(sorted(seeds) == list(range(1000, 1048))),
            tri_set_matches_claim=(tri == CLAIM_I),
            old_set_matches_claim=(old == CLAIM_OLD),
            old_subset_of_tri=old <= tri,
            ii_m13_excludes_none=(len(ii13) == 0),
            max_ratio_rounds_to_11_97=(max_ratio.quantize(Decimal('0.01')) == CLAIM_MAX_RATIO),
            max_ratio_below_26=(max_ratio < 26),
            no_boundary_equalities=(len(eq) == 0),
            dec_and_bin_verdicts_agree=True,   # asserted above
        ),
    )
    out = dict(summary=summary, rows=rows)
    (HERE / 'results').mkdir(exist_ok=True)
    (HERE / 'results' / 'c5_spectra.json').write_text(json.dumps(out, indent=1))

    print(f'entries: {n}, seeds {min(seeds)}..{max(seeds)}')
    print('seed  s(normalized, sorted)                 (s2+s3)/s1  (i)excl  g1/(4g2)  old  s1/s3   (ii,m=13)')
    for r in rows:
        s = [float(x) for x in r['s_sorted_normalized']]
        print(f"{r['seed']}  [{s[0]:.4f}, {s[1]:.6f}, {s[2]:.6f}]   "
              f"{float(r['tri_ratio_s2_plus_s3_over_s1']):.6f}   {str(r['tri_excluded']):5}    "
              f"{float(r['old_ratio_g1_over_4g2']):.6f}  {str(r['old_excluded']):5}  "
              f"{float(r['s1_over_s3']):7.4f}  {r['ii_m13_excluded']}")
    print('(i) excluded   :', sorted(tri))
    print('old excluded   :', sorted(old))
    print('(ii) m=13 excl :', sorted(ii13))
    print('max s1/s3      :', max_ratio, 'at seed', max_row['seed'])
    print('closest to (i) boundary :', tri_close['seed'], tri_close['tri_ratio_s2_plus_s3_over_s1'])
    print('closest to old boundary :', old_close['seed'], old_close['old_ratio_g1_over_4g2'])
    print('(ii) first excludes something for m <=',
          max((m for m, v in ii_by_m.items() if v), default=None),
          '; m=5:', ii_by_m[5], '; m=6:', ii_by_m[6])
    print('#gmax/gmin<4:', summary['n_gmax_over_gmin_below_4'],
          ' #g1/g2<4:', summary['n_g1_over_g2_below_4'])
    print('checks:', json.dumps(summary['checks'], indent=1))
    ok = all(summary['checks'].values())
    print('ALL CHECKS PASS' if ok else 'SOME CHECK FAILED')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
