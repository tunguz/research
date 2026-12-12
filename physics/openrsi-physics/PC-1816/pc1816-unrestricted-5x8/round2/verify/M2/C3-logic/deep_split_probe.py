#!/usr/bin/env python3
"""Verifier C3-logic: depth-limited case splitting on coincidence literals (closure-guided DPLL).
For a library core whose certificate needs non-coincidences and whose one-level split (T3) did not
close: prove(C, Nfix) = closure(E_all, C, Nfix) closes, or [closure(E_all, C, Nfix + every other
cross pair) closes using some non-coincidence n not in Nfix, and prove(C+{n}, Nfix) and
prove(C, Nfix+{n}) both hold].  Depth limit D (number of nested splits).  Exact if it returns True
(every leaf is a closure certificate whose hypotheses are exactly the branch conditions); this probe
only records the outcome, it does not export the leaf certificates.
usage: deep_split_probe.py OUT.jsonl DEPTH TIME_CAP_S
"""
import itertools
import json
import os
import sys
import time

sys.dont_write_bytecode = True
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
TRACK = os.path.join(ROOT, 'round2/steered/coincident')
HERE = os.path.dirname(os.path.abspath(__file__))


def vk(p):
    a, b = tuple(p[0]), tuple(p[1])
    return (a, b) if a < b else (b, a)


def worker(args):
    sys.dont_write_bytecode = True
    task, depth = args
    if TRACK not in sys.path:
        sys.path.insert(0, TRACK)
    import cclosure as CC
    t0 = time.time()
    E_all = task['E_all']
    V = [(x, i) for x in range(5) for i in range(3)]
    cross = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    stats = {'leaves': 0, 'runs': 0}

    def prove(C, Nf, d):
        stats['runs'] += 1
        c, u = CC.certify_comb(5, E_all, sorted(C), sorted(Nf), 4)
        if c is not None:
            stats['leaves'] += 1
            return True
        if d == 0:
            return False
        others = [p for p in cross if p not in C and p not in Nf]
        stats['runs'] += 1
        c, u = CC.certify_comb(5, E_all, sorted(C), sorted(Nf | set(others)), 4)
        if c is None:
            return False
        new = [tuple(map(tuple, p)) for p in u['N'] if tuple(map(tuple, p)) not in Nf]
        if not new:
            return False
        n = new[0]
        return prove(C | {n}, Nf, d - 1) and prove(C, Nf | {n}, d - 1)

    ok = prove(frozenset(), frozenset(), depth)
    return {'file': task['file'], 'nN': task['nN'], 'depth': depth, 'unconditional': ok,
            'leaves': stats['leaves'], 'runs': stats['runs'], 'sec': round(time.time() - t0, 1)}


def main():
    outp, depth, cap = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
    lib = json.load(open(os.path.join(TRACK, 'lib/P5.json')))
    arch = {}
    for src in lib['sources']:
        tag, path = src.split('=', 1)
        arch[tag] = json.load(open(os.path.join(TRACK, path)))['cores']
    T3 = {json.loads(l)['file']: json.loads(l)['T3_all_cases_close'] for l in open(os.path.join(HERE, 'closure_probe.jsonl'))}
    cdir = os.path.join(TRACK, 'lib/P5_certs_v2')
    tasks = []
    for fn in sorted(os.listdir(cdir)):
        c = json.load(open(os.path.join(cdir, fn)))
        nN = len(c.get('noncoincidences', []))
        if nN >= 1 and not T3.get(fn, False):
            s = c['source']
            tasks.append({'file': fn, 'nN': nN, 'E_all': sorted({vk(p) for p in arch[s['archive']][s['archive_index']]})})
    done = set()
    if os.path.exists(outp):
        done = {json.loads(l)['file'] for l in open(outp)}
    tasks = [t for t in tasks if t['file'] not in done]
    print(f'{len(tasks)} tasks depth {depth} cap {cap}s', flush=True)
    import multiprocessing as mp
    ctx = mp.get_context('spawn')
    t0 = time.time()
    pool = ctx.Pool(2)
    try:
        with open(outp, 'a') as fh:
            for j, r in enumerate(pool.imap_unordered(worker, [(t, depth) for t in tasks])):
                fh.write(json.dumps(r) + '\n')
                fh.flush()
                if j % 10 == 0 or r['unconditional']:
                    print(f'[{time.time()-t0:7.1f}s] {j+1}/{len(tasks)} {r["file"]} uncond={r["unconditional"]} runs={r["runs"]} {r["sec"]}s', flush=True)
                if time.time() - t0 > cap:
                    print('time cap reached; stopping (partial results kept)', flush=True)
                    break
    finally:
        pool.terminate()
        pool.join()
    print('done', flush=True)


if __name__ == '__main__':
    main()
