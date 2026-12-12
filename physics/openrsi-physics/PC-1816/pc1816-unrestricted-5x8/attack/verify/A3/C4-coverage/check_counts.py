#!/usr/bin/env python3
"""C4 audit (adversarial verification of track A3's coincident-ray loop).

Checks, read-only on A3's files:
  1. counts in results/coincident_state.json vs the claim (593 = 160 inherited + 433 new;
     new = 419 exact + 14 numerical; 445 exact / 148 numerical in total);
  2. the 160 inherited cores are exactly the cores of results/state.json that are valid
     without the distinct-ray assumption (numerical, or exact with exact_coincident);
  3. the coincident-mode preload filter keeps 154 = 133 numerical + 21 exact-coincident
     archived cores, and A2's confirmation of the numerical ones (region m = 13 for 5x8,
     m = 15 for 4x11; realizer allows coincident rays);
  4. log consistency (iteration lines, EXACT / numerical / REDO / REALIZABLE counts, stop line);
  5. re-certification of every exact core (inherited + new + preloaded exact-coincident) with
     (a) Astra's find_obstruction(distinct_rays=False, power 6) and
     (b) an independent re-implementation (indep_mp.py) of the metric-power closure.
Writes check_counts.json next to this file.
"""
import collections
import json
import os
import re
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
A3 = os.path.join(ROOT, 'attack/state/cegar5x8')
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
sys.path.insert(1, os.path.join(ROOT, 'followup'))
from check_metric_power_cores import find_obstruction  # noqa: E402
import indep_mp  # noqa: E402


def canon_core(C):
    return sorted(tuple(sorted((tuple(u), tuple(v)))) for u, v in C)


def main():
    out = {}
    st = json.load(open(os.path.join(A3, 'results/coincident_state.json')))
    main_st = json.load(open(os.path.join(A3, 'results/state.json')))
    pre_all = json.load(open(os.path.join(A3, 'preload_cores.json')))['cores']
    cores, info = st['cores'], st['core_info']
    n = len(cores)
    inh = [k for k, i in enumerate(info) if 'inherited_from' in i]
    new = [k for k, i in enumerate(info) if 'inherited_from' not in i]
    out['total_cores'] = n
    out['inherited'] = len(inh)
    out['inherited_are_first_block'] = inh == list(range(len(inh)))
    out['new'] = len(new)
    out['new_kinds'] = dict(collections.Counter(info[k]['kind'] for k in new))
    out['all_kinds'] = dict(collections.Counter(i['kind'] for i in info))
    out['new_exact_flag_coincident'] = dict(collections.Counter(bool(info[k].get('exact_coincident'))
                                                              for k in new if info[k]['kind'] == 'exact'))
    out['run'] = {k: v for k, v in st['runs'][-1].items() if k not in ('args',)}
    out['run_args_coincident'] = st['runs'][-1]['args'].get('coincident')
    out['n_runs_in_state'] = len(st['runs'])

    # 2. inherited cores vs main state
    mi = main_st['core_info']
    valid_main = [k for k, i in enumerate(mi) if i['kind'] != 'exact' or i.get('exact_coincident')]
    excluded_main = [k for k in range(len(mi)) if k not in set(valid_main)]
    out['main_state'] = {'cores': len(main_st['cores']),
                         'valid_without_distinct': len(valid_main),
                         'valid_split': dict(collections.Counter(mi[k]['kind'] for k in valid_main)),
                         'excluded_distinct_only': len(excluded_main)}
    inh_set = collections.Counter(tuple(map(tuple, map(lambda e: tuple(map(tuple, e)), canon_core(cores[k]))))
                                  for k in inh)
    val_set = collections.Counter(tuple(map(tuple, map(lambda e: tuple(map(tuple, e)), canon_core(main_st['cores'][k]))))
                                  for k in valid_main)
    out['inherited_equals_main_valid_multiset'] = inh_set == val_set
    exc_set = set(tuple(map(tuple, map(lambda e: tuple(map(tuple, e)), canon_core(main_st['cores'][k]))))
                  for k in excluded_main)
    out['any_inherited_is_distinct_only_core'] = any(c in exc_set for c in inh_set)
    # the excluded (distinct-only) main-run cores must really lack a coincident certificate
    out['excluded_main_with_coincident_cert (should be 0)'] = sum(
        find_obstruction(5, main_st['cores'][k], 6, False) is not None for k in excluded_main)

    # 3. preload filter
    pre = [c for c in pre_all if (not c['exact']) or c['exact_coincident']]
    out['preload_coincident_mode'] = {'total': len(pre), 'numerical': sum(not c['exact'] for c in pre),
                                      'exact_coincident': sum(c['exact'] for c in pre),
                                      'by_source': dict(collections.Counter(c['source'] for c in pre))}
    out['preload_m_tested'] = dict(collections.Counter(f"{c['source']} m={c['m_tested']}" for c in pre))
    re_c = [find_obstruction(5, c['edges'], 6, False) is not None for c in pre_all]
    out['preload_exact_coincident_flag_recomputed_matches'] = all(
        rc == c['exact_coincident'] for rc, c in zip(re_c, pre_all))
    out['preload_numerical_with_coincident_cert'] = sum(rc for rc, c in zip(re_c, pre_all) if not c['exact'])
    # A2 table consistency (numerical preloads: realizable_in_region False, residual >= TOL)
    table = json.load(open(os.path.join(ROOT, 'attack/state/cores/core_table.json')))['cores']
    tb = {(r['source'], r['index']): r for r in table}
    bad = []
    for c in pre:
        r = tb[(c['source'], c['index'])]
        if r['realizable_in_region'] or r['min_residual2_over_region'] < 1e-20 or \
                canon_core(r['edges']) != canon_core(c['edges']):
            bad.append([c['source'], c['index']])
        if (c['source'] == '5x8' and r['m'] != 13) or (c['source'] == '4x11' and r['m'] != 15):
            bad.append([c['source'], c['index'], 'm', r['m']])
    out['preload_vs_A2_table_inconsistent'] = bad
    res_pre = sorted(tb[(c['source'], c['index'])]['min_residual2_over_region'] for c in pre if not c['exact'])
    out['preload_numerical_A2_min_residual2'] = {'min': res_pre[0], 'n_below_1e-16': sum(r < 1e-16 for r in res_pre),
                                                 'n_below_1e-14': sum(r < 1e-14 for r in res_pre)}

    # 4. log
    log = open(os.path.join(A3, 'logs/coincident.log')).read().splitlines()
    its = [l for l in log if re.search(r'\] it \d+:', l)]
    out['log'] = {'iteration_lines': len(its),
                  'EXACT': sum(' EXACT core ' in l for l in its),
                  'numerical': sum(' numerical core ' in l for l in its),
                  'REDO': sum(' REDO' in l for l in its),
                  'REALIZABLE': sum('REALIZABLE' in l for l in log),
                  'recheck_lines': sum('realizable on recheck' in l for l in log),
                  'GAME_FOUND': sum('GAME FOUND' in l for l in log),
                  'UNSAT': sum('UNSAT' in l for l in log),
                  'exact_lines_with_cert_False': sum('coincident-rays cert False' in l for l in its),
                  'header': log[:2], 'stop_line': [l for l in log if 'stopped' in l]}
    nums = sorted(int(re.search(r'\] it (\d+):', l).group(1)) for l in its)
    out['log']['iteration_numbers_contiguous_1_to_N'] = nums == list(range(1, len(nums) + 1))
    out['log']['redo_lines'] = [l for l in its if ' REDO' in l]
    out['log']['numerical_lines'] = [l for l in its if ' numerical core ' in l]

    # 5. re-certify all exact cores
    t0 = time.time()
    ex_idx = [k for k in range(n) if info[k]['kind'] == 'exact']
    astra_c = [find_obstruction(5, cores[k], 6, False) is not None for k in ex_idx]
    indep_c = [indep_mp.contradiction(5, cores[k], 6, distinct=False) for k in ex_idx]
    pre_ex = [c for c in pre if c['exact']]
    astra_p = [find_obstruction(5, c['edges'], 6, False) is not None for c in pre_ex]
    indep_p = [indep_mp.contradiction(5, c['edges'], 6, distinct=False) for c in pre_ex]
    # numerical cores: is any of them exactly certifiable with coincident rays? (monotonicity says no
    # for those extracted in coincident mode)
    nu_idx = [k for k in range(n) if info[k]['kind'] != 'exact']
    nu_c = [k for k in nu_idx if find_obstruction(5, cores[k], 6, False) is not None]
    nu_d = [k for k in nu_idx if find_obstruction(5, cores[k], 6, True) is not None]
    out['recert'] = {'exact_cores': len(ex_idx), 'astra_coincident_certified': sum(astra_c),
                     'indep_coincident_certified': sum(indep_c),
                     'disagreements': [ex_idx[j] for j in range(len(ex_idx)) if astra_c[j] != indep_c[j]],
                     'preloaded_exact_coincident': len(pre_ex), 'astra_pre': sum(astra_p), 'indep_pre': sum(indep_p),
                     'numerical_cores_with_coincident_cert': nu_c,
                     'numerical_cores_with_distinct_cert': nu_d,
                     'numerical_with_distinct_cert_inherited?': [('inherited_from' in info[k]) for k in nu_d],
                     'time_s': time.time() - t0}
    # independent implementation with distinct rays on the main-run distinct-only cores (sanity of indep)
    dd = [indep_mp.contradiction(5, main_st['cores'][k], 6, distinct=True) for k in excluded_main]
    dc = [indep_mp.contradiction(5, main_st['cores'][k], 6, distinct=False) for k in excluded_main]
    out['indep_on_main_distinct_only_cores'] = {'n': len(excluded_main), 'certified_distinct': sum(dd),
                                                'certified_coincident (should be 0)': sum(dc)}

    # numerical new cores detail
    out['new_numerical_detail'] = [{'idx': k, 'it': info[k]['it'], 'n_edges': info[k]['n_edges'],
                                    'settings': info[k]['settings_used'], 'residual2': info[k]['residual2'],
                                    'state': info[k]['state'], 'active': info[k]['active'],
                                    'confirm_stage': info[k].get('confirm_stage'), 'redo': info[k].get('redo')}
                                   for k in new if info[k]['kind'] != 'exact']
    json.dump(out, open(os.path.join(HERE, 'check_counts.json'), 'w'), indent=1, default=str)
    print(json.dumps(out, indent=1, default=str))


if __name__ == '__main__':
    main()
