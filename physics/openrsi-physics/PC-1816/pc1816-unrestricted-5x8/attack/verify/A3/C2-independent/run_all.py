#!/usr/bin/env python3
"""Run the independent engine on every core of the A3 state file and the preload file.

Usage: python -B run_all.py [--workers 2]
Writes results/run_all.json (per-core verdicts and counts) and results/proofs_*.json
(explicit proofs, re-checked by proof_check.py inside this script and separately).
"""
import argparse
import collections
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
STATE = os.path.normpath(os.path.join(HERE, '../../../state/cegar5x8/results/state.json'))
PRELOAD = os.path.normpath(os.path.join(HERE, '../../../state/cegar5x8/preload_cores.json'))
OUT = os.path.join(HERE, 'results')


def job(args):
    from mp_engine import Closure
    from proof_check import check_proof
    label, edges, modes, want_proofs, cert = args
    out = {'label': label, 'settings_used': len({u[0] for e in edges for u in e}), 'n_edges': len(edges)}
    proofs = []
    for (L, distinct) in modes:
        t = time.time()
        C = Closure(5, edges, L, distinct)
        c = C.run()
        key = 'L%d_%s' % (L, 'dist' if distinct else 'coinc')
        out[key] = c is not None
        out[key + '_rounds'] = C.rounds
        out[key + '_time'] = round(time.time() - t, 3)
        if c is not None and (L, distinct) in want_proofs:
            pf = C.proof()
            ok, msg = check_proof(edges, distinct, pf, 5)
            out[key + '_proof_ok'] = ok
            out[key + '_proof_msg'] = msg
            out[key + '_proof_steps'] = len(pf['steps'])
            out[key + '_proof_maxexp'] = pf['max_abs_exponent']
            out[key + '_proof_uses_distinct'] = pf['uses_distinct']
            proofs.append({'label': label, 'edges': edges, 'distinct': distinct, 'L': L, 'nsettings': 5,
                           'proof': pf})
    if cert is not None:
        # validate the stored find_obstruction certificate against our own closure (L = 6, distinct):
        # continue rounds (past our first contradiction) until the certificate facts appear or fixpoint
        C = Closure(5, edges, 6, True, stop_at_contradiction=False)
        a, b = C.vid(cert['a']), C.vid(cert['b'])

        def present():
            if cert['rule'] == 'positivity':
                return C.has_O(a, b, cert['m']) and C.has_P(a, b, cert['k'])
            if cert['rule'] == 'distinct_rays':
                return a != b and C.has_P(a, b, 0)
            return False
        ok = present()
        t0 = time.time()
        while not ok and time.time() - t0 < 60:
            added = C.one_round()
            ok = present()
            if not added:
                break
        out['stored_cert_rule'] = cert['rule']
        out['stored_cert_facts_derived'] = ok
    return out, proofs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--limit', type=int, default=None)
    a = ap.parse_args()
    os.makedirs(OUT, exist_ok=True)
    st = json.load(open(STATE))
    pre = json.load(open(PRELOAD))['cores']
    jobs = []
    for i, (C, info) in enumerate(zip(st['cores'], st['core_info'])):
        kind = info['kind']
        if kind == 'exact':
            modes = [(4, True), (6, True), (4, False), (6, False)]
            want = {(4, True), (6, False)}
            cert = info.get('certificate')
        else:
            modes = [(6, True), (8, True), (6, False)]
            want = set()
            cert = None
        jobs.append(('new%d_%s' % (i, kind), C, modes, want, cert))
    for j, c in enumerate(pre):
        modes = [(4, True), (6, True), (8, True), (12, True), (4, False), (6, False)]
        want = {(6, True), (6, False)}
        jobs.append(('pre%d_%s%d' % (j, c['source'], c['index']), c['edges'], modes, want, None))
    if a.limit:
        jobs = jobs[:a.limit]
    t = time.time()
    results, proofs = [], []
    if a.workers > 1:
        import multiprocessing as mp
        ctx = mp.get_context('spawn')
        with ctx.Pool(a.workers) as pool:
            for k, (r, p) in enumerate(pool.imap(job, jobs, chunksize=2)):
                results.append(r)
                proofs.extend(p)
                if k % 50 == 0:
                    print(k, round(time.time() - t, 1), flush=True)
    else:
        for k, jb in enumerate(jobs):
            r, p = job(jb)
            results.append(r)
            proofs.extend(p)
            if k % 50 == 0:
                print(k, round(time.time() - t, 1), flush=True)
    json.dump({'results': results, 'elapsed_s': time.time() - t}, open(os.path.join(OUT, 'run_all.json'), 'w'),
              indent=0)
    json.dump({'proofs': proofs}, open(os.path.join(OUT, 'proofs.json'), 'w'))
    print('done', len(results), 'jobs in', round(time.time() - t, 1), 's; proofs', len(proofs))


if __name__ == '__main__':
    main()
