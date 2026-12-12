#!/usr/bin/env python3
"""C4-stress: re-derive the bookkeeping of the coincident-ray run from the state files and
re-run Astra's find_obstruction on every core (distinct_rays=False and True, power 6 and 4).
Read-only on the track's files; writes recertify.json next to this file."""
import json, os, sys, collections, time
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
TR = os.path.join(ROOT, 'attack/state/cegar5x8')
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'followup'))
from check_metric_power_cores import find_obstruction  # noqa


def key(C):
    return tuple(sorted(tuple(sorted((tuple(u), tuple(v)))) for u, v in C))


def main():
    t0 = time.time()
    pre = json.load(open(os.path.join(TR, 'preload_cores.json')))['cores']
    st = json.load(open(os.path.join(TR, 'results/coincident_state.json')))
    main_st = json.load(open(os.path.join(TR, 'results/state.json')))
    out = {}
    prec = [c for c in pre if (not c['exact']) or c['exact_coincident']]
    out['preload_total'] = len(pre)
    out['preload_coincident_valid'] = len(prec)
    out['preload_coincident_split'] = dict(collections.Counter('exact' if c['exact'] else 'numerical' for c in prec))
    # re-certify the 21 exact-coincident preload cores; check the numerical ones have no coincident cert
    bad = []
    for k, c in enumerate(prec):
        ob = find_obstruction(5, c['edges'], 6, False)
        if c['exact'] and ob is None:
            bad.append(('preload_exact_without_coincident_cert', k))
    out['preload_exact_coincident_recert_fail'] = bad
    # inherited cores = numerical + exact_coincident of main run?
    mi = main_st['core_info']
    sel = [key(C) for C, i in zip(main_st['cores'], mi) if i['kind'] != 'exact' or i.get('exact_coincident')]
    ci = st['core_info']
    inh = [key(C) for C in st['cores'][:160]]
    out['inherited_equals_main_numerical_plus_exact_coincident'] = (sel == inh)
    out['main_run_split'] = dict(collections.Counter(f"{i['kind']}:{i.get('exact_coincident')}" for i in mi))
    # all cores of coincident run
    res = {'exact_recert_L6_coinc_ok': 0, 'exact_recert_L6_coinc_fail': [], 'exact_recert_L4_coinc_ok': 0,
           'numerical_with_coinc_cert_L6': [], 'numerical_with_distinct_cert_L6': [],
           'invalid_edges': [], 'same_setting_edges': []}
    for k, (C, i) in enumerate(zip(st['cores'], ci)):
        for u, v in C:
            if not (0 <= u[0] < 5 and 0 <= v[0] < 5 and 0 <= u[1] < 3 and 0 <= v[1] < 3):
                res['invalid_edges'].append(k)
            if u[0] == v[0]:
                res['same_setting_edges'].append(k)
        obc = find_obstruction(5, C, 6, False)
        if i['kind'] == 'exact':
            if obc is not None:
                res['exact_recert_L6_coinc_ok'] += 1
            else:
                res['exact_recert_L6_coinc_fail'].append(k)
            if find_obstruction(5, C, 4, False) is not None:
                res['exact_recert_L4_coinc_ok'] += 1
        else:
            if obc is not None:
                res['numerical_with_coinc_cert_L6'].append(k)
            if find_obstruction(5, C, 6, True) is not None:
                res['numerical_with_distinct_cert_L6'].append(k)
    out['coincident_state'] = res
    new = list(zip(st['cores'][160:], ci[160:]))
    out['new_split'] = dict(collections.Counter(i['kind'] for _, i in new))
    out['new_its'] = [min(i['it'] for _, i in new), max(i['it'] for _, i in new), len({i['it'] for _, i in new})]
    keys = [key(C) for C in st['cores']] + [key(c['edges']) for c in prec]
    out['duplicate_cores_among_blocking_set'] = len(keys) - len(set(keys))
    out['run_stats'] = st['runs'][-1]['stats']
    out['elapsed_s'] = time.time() - t0
    json.dump(out, open(os.path.join(HERE, 'recertify.json'), 'w'), indent=1, default=list)
    print(json.dumps(out, indent=1, default=list))


if __name__ == '__main__':
    main()
