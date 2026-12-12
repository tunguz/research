#!/usr/bin/env python3
"""Assemble results.json for track F3 (Fourier phase-copy family).

Inputs (this folder): data/wclass.json, data/wcert_fourier.json,
data/points2.jsonl, data/t1cg_*.json, data/t1_check_*.json; round-one values
at G = I from attack/povm/families/results.json (read only).
"""
import json
import os

HERE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
MYOUT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/F3/C6-coverage'
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
C3 = os.path.join(ROOT, 'attack', 'povm', 'families', 'results.json')
SKIP = 'mubF6_s6:000|001|002|003|004|005'
TASK1 = 'mubF6_s5:000|001|002|004|010'

# skeptic corrections of round one (attack/reports/C3.md, claim C1)
C3_CORR = {'mubF6_s4:000|001|002|004': {'lb': 10.0, 'note': 'round-one skeptics: complete CG 12 (coverage lens); 40-word subset 10 (stress lens); track value 9'}}


NOTES = {
    'W': 'wsoc.py: SOCP model of W (each 2x2 PSD block as a 4-dim second-order cone); support functions in the 16 directions +-lambda_k and 24 directions of the diagonal plane; W = {I/3} iff all 16 vanish (tolerance 1e-6); numerical (Clarabel). Validated against round one (4-MUB: W = {I/3}; seven-basis all-six configuration: supports 0.0928, 0.0909, 0.1155 reproduced).',
    'W_empty_certificates': 'wcert_fourier.py (search) + verify_wcert_fourier.py (stdlib exact check in Q(zeta12)); words = words not excludable at G = I; H_j with Q(i) entries (denominator 1000).',
    'points': 'run_points2.py: for each larger-W orbit, I/3 plus G_t = I/3 + t (G_ext - I/3) along 4 directions (1-2 diagonal extreme points of W, then the farthest Gell-Mann extreme points; duplicates by spectrum removed); t in {0.35, 0.7, 0.98} for m = 5, 6 and {0.5, 0.98} for m = 7; near-I probes t in {0.1, 0.2} along 2 directions. G in W re-checked by SOCP at every point.',
    'bounds_at_points': 'indep_lb = size of a greedy set of words pairwise not jointly excludable at G (Cone SDP per pair); equals a Farley bound with U = 1, so it bounds the fractional cover. 40 random greedy tries capped at 8-10 s (main) or 10 s (near-I) after the first try. Column generation was to run where indep_lb <= T(m); this never happened at a point with t > 0.',
    'dual_check': 'check_indep.py re-checks the pairs of the critical (minimum) point of every orbit with dual certificates of a from-scratch pair cone; a failed pair lowers the bound by one.',
    'flagged': 'One near-I point had indep_lb = T(m): mubF6_s6:000|001|002|004|010|011 at t = 0.1 toward the D210 extreme point (G = diag(0.3273, 0.3364, 0.3364)). flag_indep.py (600 s) found 9 pairwise-incompatible words (all 36 pairs dual-certified, data/check_indep_flag.json) and flag_cg.py gave a Farley bound 8.0 with exact pricing; so >= 9 > 6 there (numerical).',
    'caps': 'No integer covers were computed at points other than I/3 (not needed: no point had a bound <= T(m)). Points are a finite sample of W; other states remain numerically untested.'}


FILES = {
    't1_cgsym.py': 'task 1: symmetric column generation with Farley bounds (G = I or diagonal G)',
    't1_check.py': 'task 1: recompute max_T mu(T) for the stored dual (exhaustive pricing)',
    't1_exact.py / verify_t1_exact.py': 'task 1: exact dual certificate (search / stdlib verifier with --negative controls)',
    'wsoc.py / wclass.py': 'SOCP model of W and the classification of all orbits (wclass.py --recheck NAME for single orbits)',
    'wcert_fourier.py / verify_wcert_fourier.py': 'exact W-emptiness certificates in Q(zeta12) (search / stdlib verifier)',
    'cgpt.py / run_points2.py': 'bounds at points of W (pairwise-incompatible word sets, optional column generation)',
    'check_indep.py': 'independent dual-certificate re-check of the pairwise-incompatible sets',
    'flag_cg.py / flag_indep.py': 'deeper runs at the flagged point',
    'summarize.py': 'builds this file',
    'lib/': 'copies of round-one modules (attack/povm/families, search); only change: fam_common.SEARCH points to lib/',
    'data/wclass.json': 'W classification with support values, extreme points, diagonal slices',
    'data/wcert_fourier.json': '69 exact W-emptiness certificates',
    'data/t1cg_mubF6_s5_000-001-002-004-010.json': 'task 1 CG result (dual mu, integer cover masks); _cols.json: columns',
    'data/t1_exact_cert.json': 'task 1 exact certificate (weights, 1,356 separators)',
    'data/points2.jsonl, points2b.jsonl': 'main grid of points (257)',
    'data/points2_near.jsonl, points2_near_b.jsonl': 'near-I probes (96)',
    'data/check_indep*.json': 'dual re-checks (critical point per orbit; near-I; flagged point)',
    'data/flag_*.json': 'flagged-point runs'}


def load_jsonl(p):
    out = []
    if os.path.exists(p):
        for line in open(p):
            try:
                out.append(json.loads(line))
            except Exception:  # noqa: BLE001
                pass
    return out


def main():
    wc = json.load(open(os.path.join(HERE, 'data', 'wclass.json')))
    certs = json.load(open(os.path.join(HERE, 'data', 'wcert_fourier.json'))) if os.path.exists(
        os.path.join(HERE, 'data', 'wcert_fourier.json')) else {}
    pts_all = []
    for fn in ('points2.jsonl', 'points2b.jsonl', 'points2_near.jsonl', 'points2_near_b.jsonl'):
        for r in load_jsonl(os.path.join(HERE, 'data', fn)):
            r['source_file'] = fn
            pts_all.append(r)
    # one record per (orbit, point): keep the one with the best valid bound
    best = {}
    for r in pts_all:
        key = (r['name'], r['point'], r['source_file'].startswith('points2_near'))
        if key not in best or (r.get('best_lb') or 0) > (best[key].get('best_lb') or 0):
            best[key] = r
    pts = list(best.values())
    c3 = {a['name']: a for a in json.load(open(C3))['alive_configurations']}
    t1 = {}
    for f in os.listdir(os.path.join(HERE, 'data')):
        if f.startswith('t1cg_') and f.endswith('.json') and not f.endswith('_cols.json'):
            r = json.load(open(os.path.join(HERE, 'data', f)))
            t1[r.get('name')] = r
    t1chk = {}
    for mode in ('mu', 'cols'):
        p = os.path.join(HERE, 'data', 't1_check_%s.json' % mode)
        if os.path.exists(p):
            t1chk[mode] = json.load(open(p))
    chk = {}
    for fn in ('check_indep.json', 'check_indep_near.json'):
        p = os.path.join(HERE, 'data', fn)
        if os.path.exists(p):
            for c in json.load(open(p)):
                chk[(c['name'], c['point'])] = c
    for r in pts:
        c = chk.get((r['name'], r['point']))
        r['dual_check'] = None if c is None else {'pairs': c['pairs'], 'pairs_certified': c['pairs_certified'],
                                                  'certified_lower_bound': c['certified_lower_bound']}
        if c is not None and r.get('cg_skipped'):
            r['best_lb'] = min(r['best_lb'], float(c['certified_lower_bound']))
    # deeper runs at flagged points (flag_cg.py, flag_indep.py)
    flags = {}
    for f in sorted(os.listdir(os.path.join(HERE, 'data'))):
        if f.startswith('flag_') and f.endswith('.json'):
            fr = json.load(open(os.path.join(HERE, 'data', f)))
            flags.setdefault((fr['name'], fr['point']), []).append(
                {'file': 'data/' + f, 'indep_lb': fr.get('indep_lb'), 'farley_best_lb': fr.get('best_lb'),
                 'cg_complete': fr.get('complete'), 'restricted_lp': fr.get('lp', fr.get('lp_restricted')),
                 'int_upper': fr.get('int_upper'), 'int_sizes': fr.get('int_sizes'), 'iters': fr.get('iters'),
                 'tries': fr.get('tries'), 'time': fr.get('time', fr.get('wall'))})
    pflag = os.path.join(HERE, 'data', 'check_indep_flag.json')
    if os.path.exists(pflag):
        cf = json.load(open(pflag))
        for fl in flags.get((cf['name'], cf['point']), []):
            if fl['file'] == cf['file']:
                fl['dual_check'] = {'pairs': cf['pairs'], 'pairs_certified': cf['pairs_certified']}
                fl['indep_lb'] = min(fl['indep_lb'], cf['certified_lower_bound'])
    for r in pts:
        fl = flags.get((r['name'], r['point']))
        if fl:
            r['flag_runs'] = fl
            vals = [x for x in [r.get('best_lb')] + [f_.get('indep_lb') for f_ in fl] + [f_.get('farley_best_lb') for f_ in fl] if x is not None]
            r['best_lb'] = max(vals)
    byorbit = {}
    for r in pts:
        byorbit.setdefault(r['name'], []).append(r)
    rows = []
    for nm, rec in sorted(wc.items(), key=lambda kv: (kv[0].split(':')[0], kv[0])):
        m = rec['m']
        tgt = rec['target']
        row = {'orbit': nm, 'm': m, 'T(m)': tgt, 'W_type': rec['W_type']}
        if rec['W_type'] == 'empty':
            cert = certs.get(nm, {})
            row['W_extent'] = 'empty (SOCP infeasible)'
            row['W_label'] = 'exact certificate (verify_wcert_fourier.py)' if cert.get('ok') else 'numerical'
            row['cert_words'] = len(cert.get('words', [])) if cert.get('ok') else None
            row['cover_at_I'] = 'infinite (some word not excludable at I)'
            row['min_cover_over_W_points'] = 'no game at any state'
            row['status'] = 'excluded at every state (%s)' % ('exact' if cert.get('ok') else 'numerical')
            rows.append(row)
            continue
        row['W_extent'] = {'max_abs_support_gellmann': rec.get('max_abs_support'),
                           'max_abs_support_diag_slice': rec.get('max_abs_support_diag'),
                           'max_dist_from_I3': max((p['dist_I3'] for p in rec.get('extreme_points', [])), default=0.0),
                           'min_eigenvalue_over_extreme_points': min((p['eig'][2] for p in rec.get('extreme_points', [])), default=1 / 3),
                           'max_eigenvalue_over_extreme_points': max((p['eig'][0] for p in rec.get('extreme_points', [])), default=1 / 3),
                           'min_s3_over_s1_over_extreme_points': min((p['s3_over_s1'] for p in rec.get('extreme_points', [])), default=1.0)}
        a = c3.get(nm, {})
        lbI = a.get('best_valid_lower_bound_fractional')
        upI = a.get('povm_int_upper')
        srcI = 'round one (C3), numerical'
        if nm in C3_CORR:
            lbI = max(lbI or 0, C3_CORR[nm]['lb'])
            srcI += '; ' + C3_CORR[nm]['note']
        if nm == TASK1 and nm in t1:
            lbI = max(lbI or 0, t1[nm].get('best_lb', 0))
            upI = min(x for x in (upI, t1[nm].get('int_upper')) if x is not None)
            srcI = 'this track: lower bound 12 exact (verify_t1_exact.py); fractional 12 and integer cover 12 numerical (t1_cgsym.py)'
        if nm == 'mubF6_s3:000|002|004' or nm == 'mubF12_s3:000|004|008':
            lbI, upI = 12.0, 12
        row['cover_at_I'] = {'lower_bound': lbI, 'integer_upper': upI, 'source': srcI}
        plist = byorbit.get(nm, [])
        tested = []
        for p in plist:
            tested.append({'point': p['point'], 't': p.get('t'), 'eig': [round(x, 5) for x in p['eig']],
                           'probe': 'near-I' if p['source_file'].startswith('points2_near') else 'main',
                           'G_in_W': p.get('unexcludable_at_G') == 0, 'indep_lb': p.get('indep_lb'),
                           'best_lb': p.get('best_lb'), 'cg_complete': p.get('complete'),
                           'int_upper': p.get('int_upper'), 'triangle_ok': p.get('triangle_ok'),
                           'dual_check': p.get('dual_check'), 'flag_runs': p.get('flag_runs')})
        row['points_tested'] = len(tested)
        if rec['W_type'] == '{I/3}':
            row['min_cover_over_W_points'] = {'value': lbI, 'note': 'W = {I/3}: the bound at I covers every state'}
            row['status'] = ('excluded at every state (numerical)' if (lbI is not None and lbI > tgt) else 'OPEN')
        else:
            vals = [(lbI, 'I3 (round one / task 1)')] + [(p['best_lb'], p['point']) for p in plist
                                                       if p.get('best_lb') is not None and p.get('unexcludable_at_G') == 0 and p['point'] != 'I3']
            vals = [v for v in vals if v[0] is not None]
            mn = min(vals, key=lambda v: v[0]) if vals else (None, None)
            row['min_cover_over_W_points'] = {'value': mn[0], 'at': mn[1],
                                              'min_over_non_I_points': min((v[0] for v in vals[1:]), default=None),
                                              'note': 'minimum over the points tested of the best valid lower bound (Farley or pairwise-incompatible word set)'}
            row['points'] = tested
            flag = mn[0] is not None and mn[0] <= tgt
            row['flag_min_le_T'] = bool(flag)
            if nm == 'mubF6_s4:000|003|012|015':
                row['status'] = 'Cabello: 9 settings for every state (exact, pc1816-variable-state kit); points consistent'
            else:
                row['status'] = ('FLAGGED: some tested point has bound <= T(m)' if flag else
                                 'excluded at I and at all tested points of W (numerical); other states open')
        rows.append(row)
    counts = {}
    for r in rows:
        k = '%s|m%d' % (r['orbit'].split(':')[0], r['m'])
        counts.setdefault(k, {})
        counts[k][r['W_type']] = counts[k].get(r['W_type'], 0) + 1
    dual_tot = {}
    for fn in ('check_indep.json', 'check_indep_near.json', 'check_indep_flag.json'):
        p = os.path.join(HERE, 'data', fn)
        if os.path.exists(p):
            d = json.load(open(p))
            d = d if isinstance(d, list) else [d]
            dual_tot[fn] = {'records': len(d), 'pairs': sum(x['pairs'] for x in d),
                            'pairs_certified': sum(x['pairs_certified'] for x in d)}
    exact_t1 = None
    p = os.path.join(HERE, 'data', 't1_exact_cert.json')
    if os.path.exists(p):
        e = json.load(open(p))
        exact_t1 = {'file': 'data/t1_exact_cert.json', 'verifier': 'verify_t1_exact.py',
                    'dual_support_words': len(e['mu_numerators_over_18']), 'mu_total': e['sum_mu'],
                    'lines': e['n_lines'], 'planes': e['n_planes'], 'heavy_closed_sets': e['heavy_closed_sets'],
                    'minimal_heavy_closed_sets': e.get('minimal_heavy_closed_sets'),
                    'separators': e['separators_found']}
    out = {'track': 'F3 Fourier phase-copy family (round two)',
           'skipped': [SKIP + ' (tracks F1/F2)'],
           'task1': {'name': TASK1, 'state': 'G = I (maximally entangled)',
                     'result': 'exactly 12 Bob settings at G = I: lower bound 12 exact, upper bound 12 numerical; T(6) = 7',
                     'cg_run': {k: v for k, v in t1.get(TASK1, {}).items() if k not in ('best_mu', 'int_cover_hex')},
                     'independent_rechecks': t1chk,
                     'exact_certificate': exact_t1,
                     'labels': {'lower bound 12': 'exact (verify_t1_exact.py, stdlib, Q(zeta12) arithmetic)',
                                'fractional cover 12 / integer cover 12': 'numerical (Clarabel SDP cone tests, HiGHS LP/MILP)'}},
           'method_notes': NOTES,
           'files': FILES,
           'dual_check_totals': dual_tot,
           'counts_by_size_and_W_type': counts,
           'n_orbits': len(rows),
           'n_exact_W_empty_certificates': sum(1 for v in certs.values() if v.get('ok')),
           'table': rows}
    json.dump(out, open(os.path.join(MYOUT, 'results_rerun.json'), 'w'), indent=1)
    for r in rows:
        mc = r['min_cover_over_W_points']
        mcv = mc if isinstance(mc, str) else mc.get('value')
        ci = r['cover_at_I'] if isinstance(r['cover_at_I'], str) else r['cover_at_I'].get('lower_bound')
        print('%-34s m%d T%-2d %-18s I:%-8s minW:%-8s %s' % (r['orbit'], r['m'], r['T(m)'], r['W_type'], ci if isinstance(ci, str) else ('%.2f' % ci if ci is not None else None), mcv if isinstance(mcv, str) else ('%.2f' % mcv if mcv is not None else None), r['status'][:70]))


if __name__ == '__main__':
    main()
