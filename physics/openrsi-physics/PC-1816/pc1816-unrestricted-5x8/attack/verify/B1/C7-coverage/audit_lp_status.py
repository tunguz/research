#!/usr/bin/env python3
"""Coverage audit of track B1's negative search for P4 cores 16, 21, 22 (claim C7).

Runs the ORIGINAL exact_engine code path (a byte-identical copy in ./repro) with wrappers
that record, for every LP the search issues, the HiGHS status (0 optimal, 1 limit,
2 infeasible, 4 numerical ...), the reduction it belongs to (mode, ref, nss, phase fix),
the degree D, the residual degrees used, and whether exactify/verify succeeded.
No deadline is imposed (so budget time-outs cannot hide anything); the per-LP time limit
is the run_batch default (60 s) and every time-limit hit is recorded.

usage: audit_lp_status.py CORE DISTINCT(0/1) MAXD PFMAXD OUTJSON
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'repro'))


def main():
    core_idx = int(sys.argv[1])
    distinct = bool(int(sys.argv[2]))
    maxD = int(sys.argv[3])
    pfD = int(sys.argv[4])
    out = sys.argv[5]
    import scipy.optimize as so
    import exact_engine as E

    state = json.load(open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/'
                           'nonmax/results/cegar_P4B11_state.json'))
    edges = [tuple(map(tuple, e)) for e in state['cores'][core_idx]]

    REDS, LPS, CUR = [], [], [None]
    orig_linprog = so.linprog

    def linprog_wrap(*a, **k):
        res = orig_linprog(*a, **k)
        if CUR[0] is not None:
            A = k.get('A_eq')
            CUR[0]['status'] = int(res.status)
            CUR[0]['message'] = str(res.message)
            CUR[0]['shape'] = list(A.shape) if A is not None else None
            if res.status == 0:
                CUR[0]['obj'] = float(res.fun)
        return res
    so.linprog = linprog_wrap

    orig_reduce = E.reduce_with_reference

    def reduce_wrap(cl, ref, **kw):
        expr, steps, residuals = orig_reduce(cl, ref, **kw)
        tag = {'mode': E.MODE[0], 'ref': ref, 'nss': E.NO_SAME_SOURCE[0], 'pf': E.PHASE_FIX[0]}
        for r in residuals:
            r['tag'] = tag
        REDS.append({'tag': tag, 'determined': sorted([list(v) for v in expr]),
                     'res_degrees_all': sorted(r['poly'].degree() for r in residuals),
                     'homogeneous': all(r['poly'].is_homogeneous() for r in residuals)})
        return expr, steps, residuals
    E.reduce_with_reference = reduce_wrap

    orig_lp = E.lp_certificate

    def lp_wrap(use, D, time_limit=120.0):
        rec = {'tag': use[0].get('tag'), 'D': D, 'used_degrees': [r['poly'].degree() for r in use],
               'nonhomog': sum(1 for r in use if not r['poly'].is_homogeneous())}
        CUR[0] = rec
        t0 = time.time()
        cert = orig_lp(use, D, time_limit=time_limit)
        rec['time'] = round(time.time() - t0, 2)
        rec['lp_cert'] = cert is not None
        LPS.append(rec)
        CUR[0] = None
        with open(out.replace('.json', '_progress.json'), 'w') as f:
            json.dump({'reductions': REDS, 'lps': LPS}, f)
        return cert
    E.lp_certificate = lp_wrap

    orig_exactify = E.exactify

    def exactify_wrap(*a, **k):
        r = orig_exactify(*a, **k)
        if CUR[0] is not None:
            CUR[0]['exactify'] = 'ok' if r is not None else 'FAILED'
        return r
    E.exactify = exactify_wrap

    result = {'core': core_idx, 'distinct': distinct, 'maxD': maxD, 'pfD': pfD, 'edges': [list(map(list, e)) for e in edges]}
    t0 = time.time()
    cert, cl = E.certify_combinatorial(4, edges, distinct)
    result['combinatorial'] = cert is not None
    result['closure_facts'] = len(cl.facts)
    result['closure_props'] = len(cl.prop) // 2
    result['closure_rels'] = len(cl.rel) // 2
    found = None
    for phase_fix, D in ((False, maxD), (True, pfD)):
        if D <= 0:
            continue
        t1 = time.time()
        c = E.certify_algebraic(4, edges, cl, max_D=D, time_limit=60.0, deadline=None, phase_fix=phase_fix)
        E.PHASE_FIX[0] = False
        result[f'time_pf{int(phase_fix)}'] = round(time.time() - t1, 1)
        if c is not None:
            found = {'phase_fix': phase_fix, 'mode': c.get('mode'), 'ref': c['reference'],
                     'D': c['positivstellensatz']['degree']}
            with open(out.replace('.json', '_CERT.json'), 'w') as f:
                json.dump(c, f)
            break
        with open(out, 'w') as f:   # checkpoint
            json.dump(dict(result, reductions=REDS, lps=LPS, found=found, partial=True), f)
    result['found'] = found
    result['total_time'] = round(time.time() - t0, 1)
    result['reductions'] = REDS
    result['lps'] = LPS
    st = {}
    for r in LPS:
        st[str(r.get('status'))] = st.get(str(r.get('status')), 0) + 1
    result['status_counts'] = st
    result['exactify_failures'] = sum(1 for r in LPS if r.get('exactify') == 'FAILED')
    with open(out, 'w') as f:
        json.dump(result, f)
    print(json.dumps({k: result[k] for k in ('core', 'distinct', 'maxD', 'pfD', 'combinatorial', 'found',
                                              'total_time', 'status_counts', 'exactify_failures')}), flush=True)


if __name__ == '__main__':
    main()
