#!/usr/bin/env python3
"""Try relabelled copies of uncertified saved cores (the engine is not relabelling-invariant).

A certificate for a relabelled copy proves the saved core unrealizable, because renaming
settings and permuting outcomes inside a setting maps realizations to realizations.  The
certificate stores the relabelling; check_certificates.py verifies that it maps the saved
core onto the certified edge set.

usage: relabel_try.py STATE_JSON P TAG --cores 16,21,22 [--tries 40] [--workers 3]
"""
import argparse
import json
import os
import random
import sys
import time
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def apply(core, sig, pis):
    return [[[sig[u[0]], pis[u[0]][u[1]]], [sig[v[0]], pis[v[0]][v[1]]]] for u, v in core]


def work(args):
    k, P, core, sig, pis, max_D, pfD, budget = args
    import exact_engine as E
    t0 = time.time()
    rel = apply(core, sig, pis)
    try:
        cert = E.certify(P, rel, max_D=max_D, budget=budget, pf_max_D=pfD)
    except Exception as ex:
        return k, sig, pis, None, f'error {ex}', time.time() - t0
    return k, sig, pis, cert, 'ok' if cert else 'none', time.time() - t0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('P', type=int)
    ap.add_argument('tag')
    ap.add_argument('--cores', required=True)
    ap.add_argument('--tries', type=int, default=40)
    ap.add_argument('--workers', type=int, default=3)
    ap.add_argument('--max-D', type=int, default=8)
    ap.add_argument('--pf-max-D', type=int, default=10)
    ap.add_argument('--budget', type=float, default=90.0)
    a = ap.parse_args()
    cores = json.load(open(a.state))['cores']
    rng = random.Random(7)
    jobs = []
    for _ in range(a.tries):
        for k in [int(x) for x in a.cores.split(',')]:
            sig = list(range(a.P))
            rng.shuffle(sig)
            pis = []
            for _x in range(a.P):
                p = [0, 1, 2]
                rng.shuffle(p)
                pis.append(p)
            jobs.append((k, a.P, cores[k], sig, pis, a.max_D, a.pf_max_D, a.budget))
    done = set()
    outdir = os.path.join(HERE, 'certificates')
    t0 = time.time()
    with get_context('spawn').Pool(a.workers) as pool:
        for k, sig, pis, cert, status, dt in pool.imap_unordered(work, jobs):
            print(f'[{time.time()-t0:6.0f}s] core {k} sig {sig} pis {pis}: {status} ({dt:.0f}s)', flush=True)
            if cert is not None and k not in done:
                done.add(k)
                cert['source'] = {'tag': a.tag, 'core_index': k}
                cert['relabeling'] = {'settings': sig, 'outcomes': pis,
                                      'meaning': 'saved vertex (x,i) -> certified vertex (settings[x], outcomes[x][i])'}
                path = os.path.join(outdir, f'{a.tag}_core{k:03d}.json')
                if not os.path.exists(path):
                    with open(path, 'w') as f:
                        json.dump(cert, f)
                    print(f'    wrote {path}', flush=True)
            if done == {int(x) for x in a.cores.split(',')}:
                pool.terminate()
                break


if __name__ == '__main__':
    main()
