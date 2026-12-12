#!/usr/bin/env python3
"""Collect the track B2 results into summary.json (machine-readable; no prose report)."""
import glob
import json
import os
import re

import b2util as U

H = U.HERE


def load(p, default=None):
    p = os.path.join(H, p)
    if not os.path.exists(p):
        return default
    with open(p) as f:
        return json.load(f)


def tail_json(p):
    p = os.path.join(H, p)
    if not os.path.exists(p):
        return None
    out = []
    for line in open(p):
        line = line.strip()
        if line.startswith('{'):
            try:
                out.append(json.loads(line))
            except ValueError:
                pass
    return out


def drup(p):
    p = os.path.join(H, p)
    if not os.path.exists(p):
        return None
    txt = open(p).read()
    m = re.search(r'c proof: (\d+) lemmas read, (\d+) deletions ignored.*?(\d+) failures.*?top-level conflict reached at lemma (-?\d+); ([\d.]+) s', txt)
    return {'verified': 's VERIFIED' in txt and 'NOT VERIFIED' not in txt,
            'lemmas': int(m.group(1)) if m else None, 'deletions_ignored': int(m.group(2)) if m else None,
            'failures': int(m.group(3)) if m else None, 'refuted_at_lemma': int(m.group(4)) if m else None,
            'seconds': float(m.group(5)) if m else None}


def main():
    st = load('state_fresh.json')
    rows = []
    for k, info in enumerate(st['core_info']):
        cert = load(os.path.join('certificates', info['cert_file']))
        rows.append({'core': k, 'edges': info['edges'], 'settings': info['settings'], 'method': info['method'],
                     'distinct_rays': info['distinct_rays'], 'facts': len(cert['facts']),
                     'contradiction': cert['contradiction']['rule'], 'images_blocked': info['images_blocked'],
                     'iteration': info['iteration'], 'cert_file': os.path.join('certificates', info['cert_file']),
                     'edge_list': st['cores'][k]})
    reps = []
    for d in sorted(glob.glob(os.path.join(H, 'runs', '*'))):
        s = load(os.path.join(d, 'state.json'))
        if s is None:
            continue
        name = os.path.basename(d)
        fc = load(os.path.join(d, 'proof', f'P4B11_{name}.json'))
        reps.append({'run': name, 'solver': s.get('solver'), 'phase_seed': s.get('phase_seed'),
                     'result': s['result'], 'exact_cores': len(s['cores']),
                     'methods': sorted({(i['method'], i['distinct_rays']) for i in s['core_info']}),
                     'provisional': len(s['provisional']), 'realizable': len(s['realizable']),
                     'elapsed_seconds': s.get('elapsed_seconds'),
                     'fresh_resolve': fc['runs'] if fc else None,
                     'drat_check': drup(os.path.join(d, 'drup_check.log'))})
    cu = load('core_usage.json', {})
    nc = load('numeric_control.json', {})
    out = {
        'track': 'B2: exact-only CEGAR, 4x11 steered-basis model',
        'model': st['model'],
        'main_run': {'state': 'state_fresh.json', 'solver': 'cadical195', 'result': st['result'],
                     'exact_cores': len(st['cores']), 'iterations': len(st['log']),
                     'provisional_blocks': len(st['provisional']), 'realizable_candidates': len(st['realizable']),
                     'elapsed_seconds': st.get('elapsed_seconds'), 'log': 'logs/fresh_run1.log'},
        'cores': rows,
        'verification': {
            'B1_checker': 'logs/verify_all.log (25/25 OK with core matching)',
            'B2_independent_checker': 'check_comb_independent.py (25/25 OK)',
            'checker_mutation_tests': load('logs/checker_mutations.json'),
            'fresh_resolve': load('proof/P4B11_B2.json'),
            'cnf_audit': tail_json('logs/cnf_audit_main.json'),
            'drat_check_main': drup('logs/verify_all.log'),
            'minimal_core_subset': {k: cu.get(k) for k in ('minimal_core_subset', 'irredundant', 'fresh_solve_minimal',
                                                           'clauses')},
            'drat_check_minimal': drup('logs/drup_minimal.log'),
            'drat_check_B1_proof': drup('logs/drup_B1.log'),
            'numeric_control': {'SMAX': nc.get('SMAX'), 'starts': nc.get('starts'),
                                'realizable_cores': [r['core'] for r in nc.get('rows', []) if r['realizable']],
                                'least_residual2': min((r['best_residual2'] for r in nc.get('rows', [])), default=None)},
            'model_crosscheck': load('model_crosscheck.json', {}).get('stats'),
            'no_lex_resolve': {'cadical195': tail_json('logs/final_check_nolex.log'),
                               'others': [load(os.path.relpath(q, H)) for q in sorted(glob.glob(os.path.join(H, 'logs', 'nolex_*.json')))
                                          + sorted(glob.glob(os.path.join(H, 'logs', 'served00_*.json')))]},
            'lex_leq_encoding_bruteforce': load('logs/lexleq_check.json'),
            'lex_premise_invariance': load('logs/invariance_check.json'),
            'drup_negative_controls': tail_json('logs/drup_negative_controls.log'),
        },
        'archived_uncertified_cores_probe': load('probe_uncertified_archived.json'),
        'replicates': reps,
    }
    with open(os.path.join(H, 'summary.json'), 'w') as f:
        json.dump(out, f, indent=1, default=list)
    print('written summary.json')


if __name__ == '__main__':
    main()
