#!/usr/bin/env python3
"""C7 stress: re-run the B1 engine (local copy) on P4 cores with LP-status / exactify instrumentation.

usage: repro_instrumented.py STATE cores(maxcsv) maxD pfD distinct(0/1) budget(-1=None) out.json
Logs every LP status (0 ok, 1 limit, 2 infeasible, 4 numerical), every exactify failure after an
LP success, and every verify_identity failure: those would be silent 'none' answers.
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import scipy.optimize as so

_orig = so.linprog
LPLOG = []


def wrapped(*a, **k):
    t0 = time.time()
    r = _orig(*a, **k)
    A = k.get('A_eq')
    LPLOG.append({'status': int(r.status), 'msg': str(r.message)[:90], 'dt': round(time.time() - t0, 2),
                  'shape': list(A.shape) if A is not None else None})
    return r


so.linprog = wrapped
import exact_engine as E

EXLOG = []
_ex = E.exactify


def ex_wrapped(*a, **k):
    r = _ex(*a, **k)
    EXLOG.append(r is not None)
    if r is None:
        print('    !! LP succeeded but exactify returned None (D=%s)' % (a[1],), flush=True)
    return r


E.exactify = ex_wrapped
_vi = E.verify_identity
VILOG = []


def vi_wrapped(*a, **k):
    r = _vi(*a, **k)
    VILOG.append(r)
    if not r:
        print('    !! verify_identity failed', flush=True)
    return r


E.verify_identity = vi_wrapped


def main():
    state, cs, maxD, pfD, distinct, budget, out = sys.argv[1:8]
    cores = json.load(open(state))['cores']
    idx = [int(x) for x in cs.split(',')]
    budget = None if float(budget) < 0 else float(budget)
    results = {}
    for k in idx:
        LPLOG.clear(); EXLOG.clear(); VILOG.clear()
        t0 = time.time()
        print(f'=== core {k}: maxD={maxD} pfD={pfD} distinct={distinct} budget={budget}', flush=True)
        cert = E.certify(4, cores[k], allow_distinct=(distinct == '1'), max_D=int(maxD), verbose=True,
                         time_limit=60.0, budget=budget, pf_max_D=int(pfD))
        st = {}
        for l in LPLOG:
            st[l['status']] = st.get(l['status'], 0) + 1
        results[k] = {'cert': cert is not None, 'method': cert['method'] if cert else None,
                      'time': round(time.time() - t0, 1), 'n_lp': len(LPLOG), 'lp_status_counts': st,
                      'max_lp_time': max([l['dt'] for l in LPLOG], default=0),
                      'lp_nonstandard': [l for l in LPLOG if l['status'] not in (0, 2)],
                      'exactify_fail': EXLOG.count(False), 'verify_fail': VILOG.count(False),
                      'max_lp_shape': max([l['shape'] for l in LPLOG if l['shape']], default=None)}
        print('RESULT', k, json.dumps(results[k]), flush=True)
        if cert:
            with open(os.path.join(HERE, f'found_cert_P4_core{k:03d}_{maxD}_{pfD}_{distinct}.json'), 'w') as f:
                json.dump(cert, f)
        with open(out, 'w') as f:
            json.dump(results, f, indent=1)


if __name__ == '__main__':
    main()
