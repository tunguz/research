#!/usr/bin/env python3
"""Collect all track-C3 results into results.json (and print a summary)."""
import json
import os
from collections import Counter, defaultdict

HERE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families'
OUTDIR = os.path.dirname(os.path.abspath(__file__))
D = os.path.join(HERE, 'data')


def load_jsonl(p):
    if not os.path.exists(p):
        return []
    return [json.loads(l) for l in open(p)]


def family_of(name):
    head, var = name.split(':', 1)
    if head.startswith('mubF'):
        return head.split('_')[0] + '_' + head.split('_')[1], 'std+F-phase-copies'
    fam = ''.join(ch for ch in head.split('_')[0] if ch.isalpha())
    v = var.split('_')[0]
    return fam, v


def main():
    recs = {}
    for f in ['res_real_S5.jsonl', 'res_real_S5_W.jsonl', 'res_queue1.jsonl', 'res_queue2.jsonl']:
        for r in load_jsonl(os.path.join(D, f)):
            old = recs.get(r['name'])
            # prefer records carrying a W verdict
            if old is None or ('verdict' in r) or ('povm_lp' in r and r.get('povm_lp') is not None):
                recs[r['name']] = r
    wc_real = json.load(open(os.path.join(D, 'wcert_cfg_real_S5_W.json'))) if os.path.exists(os.path.join(D, 'wcert_cfg_real_S5_W.json')) else {}
    wc_cplx = json.load(open(os.path.join(D, 'wcert_complex.json'))) if os.path.exists(os.path.join(D, 'wcert_complex.json')) else {}
    sub = {}
    import glob
    for p in sorted(glob.glob(os.path.join(D, 'subset_lb*.json'))):
        for k, v in json.load(open(p)).items():
            sub.setdefault(k, []).extend(v)
    tri = {}
    for f, fam in [('tri_cover_real120.json', 'real'), ('tri_cover_eis21.json', 'eis'), ('tri_cover_gauss26.json', 'gauss')]:
        p = os.path.join(D, f)
        if os.path.exists(p):
            R = json.load(open(p))
            tri[fam] = {'seeds': len(R), 'region_empty': sum(r['region_empty'] for r in R), 'exact': fam == 'real'}
    table = defaultdict(Counter)
    alive = []
    for nm, r in recs.items():
        fam, var = family_of(nm)
        key = '%s:%s:m%s' % (fam, var, r.get('m'))
        if 'error' in r:
            table[key]['error'] += 1
        elif 'verdict' in r:
            if r['verdict'].startswith('W empty'):
                exact = (nm in wc_real and wc_real[nm].get('ok')) or (nm in wc_cplx and wc_cplx[nm].get('ok'))
                table[key]['W_empty_exact' if exact else 'W_empty_numerical'] += 1
            else:
                table[key]['other_verdict'] += 1
        else:
            table[key]['alive'] += 1
            a = {k: r.get(k) for k in ('name', 'm', 'target', 'cg_state', 'W_tmax', 'proj_lp_cons', 'proj_milp_cons',
                                       'povm_lp', 'povm_lp_complete', 'povm_lower', 'povm_int_upper', 'povm_int_sizes',
                                       'unexcludable_words', 'cg_error')}
            if nm in sub:
                a['subset_lower_bounds'] = sub[nm]
            alive.append(a)
    import glob
    farley = {}
    other_states = []
    for p in glob.glob(os.path.join(D, 'farley_*.json')) + glob.glob(os.path.join(D, 'cgsym_*.json')):
        r = json.load(open(p))
        if 'name' in r:
            r = {k: v for k, v in r.items() if k not in ('hist',)}
            r['source'] = os.path.basename(p)
            if r.get('G_diag'):
                other_states.append(r)
            else:
                farley.setdefault(r['name'], []).append(r)
    m7 = []
    for p in sorted(glob.glob(os.path.join(D, 'm7_batch_*.jsonl'))):
        m7 += load_jsonl(p)
    names = {a['name'] for a in alive}
    for r in m7:
        if r['name'] not in names:
            alive.append({'name': r['name'], 'm': r['m'], 'target': r['target'], 'cg_state': 'maximally entangled',
                          'povm_lp': r.get('lp', r.get('lp_restricted')), 'povm_lp_complete': r.get('complete'),
                          'povm_lower': None, 'povm_int_upper': r.get('int_upper'),
                          'unexcludable_words': r.get('unexcludable_at_I')})
            names.add(r['name'])
    for a in alive:
        lbs = []
        if a.get('povm_lp_complete') and a.get('povm_lp') is not None:
            lbs.append(a['povm_lp'])
        for s in a.get('subset_lower_bounds', []):
            if s.get('complete') and s.get('lp') is not None:
                lbs.append(s['lp'])
        for r in farley.get(a['name'], []):
            lbs.append(r.get('best_lb', 0))
            a.setdefault('farley_or_sym_cg', []).append(r)
            if r.get('int_upper') is not None or r.get('int_upper_from_restricted_cols') is not None:
                u = r.get('int_upper', r.get('int_upper_from_restricted_cols'))
                if a.get('povm_int_upper') is None or (u is not None and u < a['povm_int_upper']):
                    a['povm_int_upper'] = u
        for r in m7:
            if r['name'] == a['name']:
                lbs.append(r.get('best_lb', 0))
                a['m7_batch'] = r
                if r.get('int_upper') is not None and (a.get('povm_int_upper') is None or r['int_upper'] < a['povm_int_upper']):
                    a['povm_int_upper'] = r['int_upper']
        a['best_valid_lower_bound_fractional'] = max(lbs) if lbs else None
        a['settings_lower_bound'] = None if not lbs else int(-(-max(lbs) // 1) if abs(max(lbs) - round(max(lbs))) > 1e-6 else round(max(lbs)))
        a['excluded_below_45_at_this_state'] = (a['settings_lower_bound'] is not None and a['settings_lower_bound'] > a['target'])
    alive.sort(key=lambda a: (a['m'] or 9, a['name']))
    out = {
        'description': 'Track C3: Cabello-type Alice families (std basis + sign/phase copies of one O). '
                       'Per-configuration records are in data/*.jsonl; this file aggregates them.',
        'counts_by_family_variant': {k: dict(v) for k, v in sorted(table.items())},
        'alive_configurations': alive,
        'triangle_cover_lemma': tri,
        'exact_W_certificates': {'real_sign_family': sum(1 for v in wc_real.values() if v.get('ok')),
                                 'complex': sum(1 for v in wc_cplx.values() if v.get('ok'))},
        'n_configurations': len(recs),
        'other_state_runs': other_states,
    }
    for p in ['deep_mub4.json']:
        if os.path.exists(os.path.join(D, p)):
            out['deep_' + p] = json.load(open(os.path.join(D, p)))
    json.dump(out, open(os.path.join(OUTDIR, 'data', 'results_reproduced.json'), 'w'), indent=1, default=str)
    print('configurations', len(recs))
    for k, v in sorted(table.items()):
        print(' ', k, dict(v))
    print('alive:')
    for a in alive:
        print(' ', a['name'], 'm', a['m'], 'tgt', a['target'], 'state', a['cg_state'], 'LB', a['best_valid_lower_bound_fractional'],
              '-> settings >=', a['settings_lower_bound'], 'upper', a['povm_int_upper'], 'excluded<45:', a['excluded_below_45_at_this_state'])


if __name__ == '__main__':
    main()
