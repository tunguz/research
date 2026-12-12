#!/usr/bin/env python3
"""Optional: smaller exact W-emptiness certificates (fewer words) for the
configurations in results/wcerts.json, by re-solving the margin SOCP of
wcert_any.cert_socp on the top-k words of the dual support (k = 2, 3, 4, 6, 8,
12, 16, 24, 40) and keeping the first exactly verified one.  Output:
results/wcerts_sparse.json (same format; every entry re-verified with
verify_wempty.check_entry).  Usage: sparsify_certs.py [--procs 2]"""
import argparse
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def job(arg):
    for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
        os.environ[v] = '1'
    import core
    import wcert_any as WA
    import verify_wempty as VW
    rec, full = arg
    lib, idx = rec['lib'], rec['idx']
    eis = (lib == 'e57')
    geo = core.Geo(core.alice_from(lib, idx))
    sup = rec.get('dual_support') or []
    for k in (2, 3, 4, 6, 8, 12, 16, 24, 40):
        if k > len(sup):
            break
        S = sup[:k]
        st, eps, Hs = WA.cert_socp(geo, S)
        if Hs is None or eps is None or eps <= 1e-9:
            continue
        for den in (10 ** 2, 10 ** 3, 10 ** 4, 10 ** 6):
            c = {'lib': lib, 'idx': list(idx), 'field': VW.FIELD_NAME[lib],
                 'words': [list(geo.words[wi]) for wi in S], 'H': WA.round_cert(Hs, eis, den)}
            try:
                VW.check_entry(c)
                return {'ok': True, 'k': k, 'den': den, 'eps': eps, 'cert': c}
            except AssertionError:
                continue
    return {'ok': False, 'cert': full}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--procs', type=int, default=2)
    args = ap.parse_args()
    cls = {(r['lib'], tuple(r['idx'])): r for r in map(json.loads, open(os.path.join(HERE, 'results', 'classify.jsonl')))}
    certs = json.load(open(os.path.join(HERE, 'results', 'wcerts.json')))['certificates']
    jobs = [(cls[(c['lib'], tuple(c['idx']))], c) for c in certs]
    import multiprocessing as mp
    ctx = mp.get_context('spawn')
    out = []
    t0 = time.time()
    from collections import Counter
    ks = Counter()
    with ctx.Pool(args.procs) as P:
        for r in P.imap(job, jobs, chunksize=8):
            out.append(r['cert'])
            ks[r.get('k', 'full')] += 1
    json.dump({'description': 'Sparse exact W-emptiness certificates (same format and meaning as wcerts.json). '
                              'Check: python3 -B verify_wempty.py results/wcerts_sparse.json',
               'certificates': out}, open(os.path.join(HERE, 'results', 'wcerts_sparse.json'), 'w'))
    print('words per certificate', dict(ks), '%.0fs' % (time.time() - t0))


if __name__ == '__main__':
    main()
