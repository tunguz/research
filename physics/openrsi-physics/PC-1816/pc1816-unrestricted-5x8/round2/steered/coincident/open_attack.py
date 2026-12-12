#!/usr/bin/env python3
"""Probe the provisional (closure-irrefutable) candidates of a coincident-ray loop (track M2).

For each open candidate (E, C): (1) numerical realizability with more starts (creal2, SMAX 7);
(2) a numerical deletion filter (drop edges/coincidences while the remainder stays numerically
unrealizable) -> numerical core; (3) the extended closure and B1's algebraic engine on that core
(cclosure.certify_alg, edges + coincidences as premises).  Any certificate found is re-checked
with check_coinc.py.  Numerical steps are evidence only; only step (3) certificates are exact.
usage: open_attack.py STATE.json --out logs/open_numerics.json [--max 6] [--starts 24] [--budget 90]
"""
import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cclosure as CC       # noqa: E402
import check_coinc as CK    # noqa: E402
import creal2               # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--out', required=True)
    ap.add_argument('--certs', default=os.path.join(HERE, 'certs', 'open_attack'))
    ap.add_argument('--max', type=int, default=6)
    ap.add_argument('--start', type=int, default=0)
    ap.add_argument('--starts', type=int, default=24)
    ap.add_argument('--filter-starts', type=int, default=8)
    ap.add_argument('--budget', type=float, default=90)
    ap.add_argument('--time-limit', type=float, default=1800)
    a = ap.parse_args()
    t0 = time.time()
    os.makedirs(a.certs, exist_ok=True)
    st = json.load(open(a.state))
    P = st['P']
    out = {'state': a.state, 'rows': []}
    for o in st['open'][a.start:a.start + a.max]:
        if time.time() - t0 > a.time_limit:
            out['stopped'] = 'time limit'
            break
        E = [tuple(map(tuple, p)) for p in o['blocked']['E']]
        C = [tuple(map(tuple, p)) for p in o['blocked']['C']]
        row = {'open_index': o['index'], 'it': o['it'], 'E': len(E), 'C': len(C)}
        t = time.time()
        ok, c, z, pb = creal2.test(P, E, C, starts=a.starts, seed0=77)
        row['numerics'] = {'realizable': bool(ok), 'residual2': float(c), 'starts': a.starts, 'seconds': round(time.time() - t, 1)}
        if ok:
            row['note'] = 'NUMERICALLY REALIZABLE minimized candidate'
            out['rows'].append(row)
            json.dump(out, open(a.out, 'w'), indent=1)
            continue
        # numerical deletion filter
        t = time.time()
        lits = [('E', p) for p in E] + [('C', p) for p in C]
        k = 0
        while k < len(lits):
            trial = lits[:k] + lits[k + 1:]
            Et = [p for kd, p in trial if kd == 'E']
            Ct = [p for kd, p in trial if kd == 'C']
            okt, ct, _, _ = creal2.test(P, Et, Ct, starts=a.filter_starts, seed0=1000 + k)
            if not okt and ct > 1e-14:
                lits = trial
            else:
                k += 1
        En = [p for kd, p in lits if kd == 'E']
        Cn = [p for kd, p in lits if kd == 'C']
        okn, cn, _, _ = creal2.test(P, En, Cn, starts=a.starts, seed0=5)
        row['numerical_core'] = {'E': [[list(u), list(v)] for u, v in En], 'C': [[list(u), list(v)] for u, v in Cn],
                                 'residual2': float(cn), 'realizable': bool(okn), 'seconds': round(time.time() - t, 1)}
        t = time.time()
        cert, used = CC.certify_alg(P, En, Cn, max_D=8, time_limit=40, budget=a.budget, pf_max_D=8)
        row['exact'] = None
        if cert is not None:
            cj = {kk: [[list(p[0]), list(p[1])] for p in used[kk]] for kk in ('E', 'C', 'N')}
            cert = json.loads(json.dumps(cert))
            cert['source'] = {'state': a.state, 'open_index': o['index']}
            CK.check(cert, cj)
            fn = f'open{o["index"]:03d}.json'
            json.dump(cert, open(os.path.join(a.certs, fn), 'w'))
            row['exact'] = {'method': cert['method'], 'degree': cert.get('positivstellensatz', {}).get('degree'),
                            'cert_file': fn, 'core': cj}
        row['exact_seconds'] = round(time.time() - t, 1)
        out['rows'].append(row)
        print(json.dumps({k: v for k, v in row.items() if k != 'numerical_core'}), flush=True)
        json.dump(out, open(a.out, 'w'), indent=1)
    out['seconds'] = round(time.time() - t0, 1)
    json.dump(out, open(a.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
