#!/usr/bin/env python3
"""Collect the machine-readable summary results.json of track M1 from the saved artifacts."""
import collections
import glob
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def load(p, default=None):
    p = os.path.join(HERE, p)
    return json.load(open(p)) if os.path.exists(p) else default


def main():
    out = {'track': 'M1 (round 2): exact 5x8 loop of the steered-basis model',
           'model_scope': ('nonmax steered-basis model: graph_sat rules 1-3 (pairwise distinct Alice rays across '
                           'settings), Bob settings = bases of steered states (T1/T2/T3), exclusions only through '
                           'cross-setting G-adjacency, K = G^-1 positive definite (Schmidt rank 3, automatic by '
                           'condition (i)); not covered: special-line Bob vectors, general POVMs, same-setting '
                           'orthogonality, coincident rays, Alice POVMs'),
           'closure_cnf': 'closure_enc.py (schemas set,pos,trans,chain,chaineig,eigR,eigP,pole,ind,hdef,perp[,dr])',
           'exact_closure_only_results': {}, 'five_by_eight': {}, 'sat_witnesses': {}, 'controls': None}
    for name in ('P4B11_M1', 'P4Ball_M1', 'P3Ball_M1', 'P4Ball_coinc_M1', 'P3Ball_coinc_M1', 'P4B11_coinc_M1'):
        info = load(f'proof/{name}.json')
        lp = load(f'proof/{name}.lexpremise.json')
        if info:
            out['exact_closure_only_results'][name] = {
                'P': info['P'], 'B': info['B'], 'cores': info['cores'], 'clauses': info['clauses'],
                'closure': info['closure'], 'runs': info['runs'], 'lex_premises_all_ok': None if lp is None else lp['all_ok'],
                'model': info.get('model', 'nonmax/graph_sat.py (rules 1-3, distinct rays)'),
                'drat_checker': 'drup_check (copy of attack/exact/cegar4x11/drup_check.c)'}
    st = load('state_5x8_final.json') or load('state_5x8.json')
    if st:
        sizes = collections.Counter()
        for p in st['provisional']:
            if p.get('superseded_by_exact') is not None:
                continue
            e = p['blocked']
            sizes[f'{len({w[0] for x in e for w in x})} settings / {len(e)} edges'] += 1
        out['five_by_eight'] = {
            'result': 'not converged: the exact formula and the conditional formula (all provisional blocks) are '
                      'both still SAT; loop stopped by its time limit',
            'state_file': 'state_5x8_final.json (= state_ladder.json with B = 8)', 'rounds': len(st['rounds']),
            'closure': st.get('closure'),
            'exact_cores': len(st['cores']), 'exact_core_info': st['core_info'],
            'exact_lazy_images': len(st['lazy_images']),
            'provisional_cores_active': sum(1 for p in st['provisional'] if p.get('superseded_by_exact') is None),
            'provisional_superseded_by_exact': sum(1 for p in st['provisional'] if p.get('superseded_by_exact') is not None),
            'provisional_sizes': dict(sizes), 'provisional_lazy_images': len(st.get('prov_lazy_images', [])),
            'realizable_candidates': len(st['realizable'])}
        fc = load('proof/P5B8_M1.json')
        if fc:
            out['five_by_eight']['exact_formula_resolve'] = fc['runs']
        fcp = load('proof/P5B8_M1_cond.json')
        if fcp:
            out['five_by_eight']['conditional_formula_resolve'] = fcp['runs']
        pm = load('prov_minimal.json')
        if pm:
            out['five_by_eight']['prov_minimal'] = {k: v for k, v in pm.items() if k != 'cores'}
    cp = os.path.join(HERE, 'certify_prov.jsonl')
    if os.path.exists(cp):
        recs = [json.loads(l) for l in open(cp)]
        out['five_by_eight']['offline_certification'] = {
            'tried': len(recs), 'certified': sum(r['certified'] for r in recs),
            'certified_by_settings': dict(collections.Counter(r['settings'] for r in recs if r['certified'])),
            'tried_by_settings': dict(collections.Counter(r['settings'] for r in recs))}
    for f in sorted(glob.glob(os.path.join(HERE, 'sat_witness_*.json'))):
        w = json.load(open(f))
        out['sat_witnesses'][os.path.basename(f)] = {
            'P': w['P'], 'B': w['B'], 'closure': w['closure'],
            'witnesses': [{k: v for k, v in x.items() if 'edges' not in k} for x in w['witnesses']]}
    import ast
    parts = []
    for fn, B, note in (('logs/loop_5x8_part1.log', 8, '4 workers'), ('logs/loop_5x8_part2.log', 8, '3 workers'),
                        ('logs/loop_5x8_part3.log', 8, '3 workers, after first promotion'),
                        ('logs/loop_5x3.log', 3, 'first SAT call did not return within ~6 min; stopped'),
                        ('logs/loop_5x5.log', 5, '3 workers, B-ladder step reusing every 5-setting core')):
        path = os.path.join(HERE, fn)
        if not os.path.exists(path):
            continue
        lines = [l for l in open(path) if 'done in' in l]
        rec = {'log': fn, 'B': B, 'rounds': len(lines), 'note': note}
        if lines:
            rec['final_stats'] = ast.literal_eval(lines[-1].split('stats ', 1)[1].strip())
            rec['loop_seconds'] = float(lines[-1].split(']')[0].strip('[ s'))
        parts.append(rec)
    out['five_by_eight']['loop_parts'] = parts
    out['five_by_eight']['totals'] = {
        'rounds': sum(p['rounds'] for p in parts),
        'sat_calls': sum(p.get('final_stats', {}).get('sat_calls', 0) for p in parts),
        'exact_lazy_hits': sum(p.get('final_stats', {}).get('lazy_hits', 0) for p in parts),
        'provisional_lazy_hits': sum(p.get('final_stats', {}).get('prov_lazy_hits', 0) for p in parts),
        'loop_seconds': sum(p.get('loop_seconds', 0) for p in parts)}
    out['ablation_P4_anyB'] = load('ablation_P4B174.json')
    out['coincident_model_crosscheck'] = [load('coinc_crosscheck_P3.json'), load('coinc_crosscheck_P4.json')]
    checks = {}
    for f in sorted(glob.glob(os.path.join(HERE, 'logs', 'drup_*.log'))):
        checks[os.path.basename(f)] = [l.strip() for l in open(f)][-2:]
    for f in sorted(glob.glob(os.path.join(HERE, 'logs', 'indep_rup_*.log'))):
        lines = [l for l in open(f) if l.startswith('{')]
        checks[os.path.basename(f)] = json.loads(lines[-1]) if lines else 'incomplete'
    out['proof_checks'] = checks
    nl = os.path.join(HERE, 'proof', 'P4Ball_coinc_nolex_M1.json')
    out['symmetry_free_P4_coincident'] = json.load(open(nl)) if os.path.exists(nl) else \
        'CaDiCaL without lex-leader clauses did not finish within the 1500 s cap (see logs/coinc_nolex_P4.log)'
    out['controls'] = load('negative_controls.json')
    json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    print(json.dumps({k: (v if k not in ('five_by_eight', 'sat_witnesses') else '...') for k, v in out.items()},
                     indent=1)[:3000])


if __name__ == '__main__':
    main()
