#!/usr/bin/env python3
"""C6-coverage audit: recount the 5x8 coincidence-branch state file and cross-check the claims.
Reads (never writes) the track folder; writes JSON to this folder.
usage: audit_state.py OUT.json"""
import json
import os
import sys
from collections import Counter

T = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'


def main():
    out = {}
    st = json.load(open(os.path.join(T, 'runs/P5B8_branchC_final.json')))
    st2 = json.load(open(os.path.join(T, 'runs/P5B8_branchC.json')))
    out['final_equals_live_state_file'] = (st == st2)
    out['keys'] = sorted(st.keys())
    out['result_field'] = st.get('result')
    out['elapsed_field'] = st.get('elapsed')
    out['n_cores'] = len(st['cores'])
    out['n_core_info'] = len(st['core_info'])
    out['n_open'] = len(st['open'])
    out['n_log'] = len(st['log'])
    out['n_converted_open'] = len(st.get('converted_open', []))
    out['stats'] = st.get('stats')
    # coincidence premises
    cC = Counter(len(c['C']) for c in st['cores'])
    cN = Counter(len(c['N']) for c in st['cores'])
    out['core_C_premises'] = dict(sorted(cC.items()))
    out['core_N_premises'] = dict(sorted(cN.items()))
    out['cores_with_coincidence'] = sum(1 for c in st['cores'] if c['C'])
    out['cores_with_C_or_N'] = sum(1 for c in st['cores'] if c['C'] or c['N'])
    out['cores_pure_edge'] = sum(1 for c in st['cores'] if not c['C'] and not c['N'])
    # does every core contain the branch coincidence c((0,0),(1,0))?  (not required; informational)
    out['cores_containing_c00c10'] = sum(1 for c in st['cores'] if [[0, 0], [1, 0]] in c['C'])
    # certificate <-> core bijection
    cd = os.path.join(T, 'certs/P5B8_branchC')
    files = sorted(f for f in os.listdir(cd) if f.endswith('.json'))
    idx = Counter()
    nosrc = []
    fn_mismatch = []
    for f in files:
        c = json.load(open(os.path.join(cd, f)))
        if 'source' not in c:
            nosrc.append(f)
            continue
        k = c['source']['core_index']
        idx[k] += 1
        if f != f'core{k:04d}.json':
            fn_mismatch.append(f)
    out['n_cert_files'] = len(files)
    out['certs_without_source'] = nosrc
    out['cert_core_index_bijection'] = (sorted(idx) == list(range(len(st['cores']))) and all(v == 1 for v in idx.values()))
    out['cert_filename_mismatch'] = fn_mismatch
    out['core_info_cert_files_match'] = all(st['core_info'][k]['cert_file'] == f'core{k:04d}.json' for k in range(len(st['core_info'])))
    # log entries: iteration numbering and outcomes
    its = [e['it'] for e in st['log']]
    out['log_its_contiguous'] = (its == list(range(len(its))))
    res = Counter((e.get('result') or 'none').split()[0] for e in st['log'])
    out['log_results'] = dict(res)
    # how many log entries have C>=1 in the candidate (branch requires c00c10)
    out['log_candidates_with_C'] = sum(1 for e in st['log'] if e['cand']['C'])
    out['log_candidates_with_c00c10'] = sum(1 for e in st['log'] if [[0, 0], [1, 0]] in e['cand']['C'])
    # open candidates numerics
    num = [o.get('numerics') for o in st['open']]
    tested = [n for n in num if n is not None]
    out['open_numerics_tested'] = len(tested)
    out['open_numerics_untested'] = sum(1 for n in num if n is None)
    out['open_untested_its'] = [o['it'] for o in st['open'] if o.get('numerics') is None]
    out['open_numerics_realizable'] = sum(1 for n in tested if n['realizable'])
    out['open_numerics_min_res2'] = min(n['residual2'] for n in tested) if tested else None
    out['open_numerics_starts'] = sorted(Counter(n['starts'] for n in tested).items())
    out['open_numerics_SMAX'] = sorted(Counter(n.get('SMAX') for n in tested).items())
    r2 = sorted(n['residual2'] for n in tested)
    out['open_numerics_res2_quantiles'] = {q: r2[int(q * (len(r2) - 1))] for q in (0.0, 0.05, 0.25, 0.5, 0.75, 1.0)} if r2 else None
    out['open_numerics_res2_below_1e-5'] = sum(1 for x in r2 if x < 1e-5)
    # open candidates: E/C sizes
    out['open_blocked_C_sizes'] = dict(Counter(len(o['blocked']['C']) for o in st['open']))
    out['open_blocked_E_sizes'] = dict(sorted(Counter(len(o['blocked']['E']) for o in st['open']).items()))
    # converted open
    out['converted_open_its'] = [o['it'] for o in st.get('converted_open', [])]
    # cores from conversions
    out['core_info_how'] = dict(Counter(str(ci.get('how', 'MISSING'))[:28] for ci in st['core_info']))
    # lazy images saved
    out['n_lazy_images_saved'] = len(st.get('lazy_images', []))
    # seg files
    segs = {}
    for s in ('seg1', 'seg2', 'seg3', 'seg4'):
        p = os.path.join(T, f'runs/P5B8_branchC_{s}.json')
        if os.path.exists(p):
            q = json.load(open(p))
            segs[s] = {'cores': len(q['cores']), 'open': len(q['open']), 'log': len(q['log']),
                       'converted': len(q.get('converted_open', [])), 'stats': q.get('stats')}
    out['segments'] = segs
    json.dump(out, open(sys.argv[1], 'w'), indent=1)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
