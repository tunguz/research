#!/usr/bin/env python3
"""Verifier C3-logic: closure-based probes of the library re-certification (track M2, claim C3).
Uses the track's own closure (cclosure.certify_comb, imported read-only; no bytecode written) on the
FULL archived edge set of each core whose certificate needs non-coincidences (N >= 1):
  T1  N = {} with all archived edges at power limit 4 does not close            (claim: N needed)
  T1b each single n in the certificate's N can be dropped? (irredundancy relative to all edges)
  T2  N = {} at power limits 6 and 10                                            (claim: 'changed nothing')
  T3  case split over the certificate's N pairs: for every nonempty S subset of N, closure with
      C = S (assumed coincident) and N' = N \\ S; if every case closes, the core is unrealizable
      for EVERY configuration (each configuration falls in exactly one case).
usage: closure_probe.py OUT.jsonl [--tests T1,T1b,T2,T3] [--limit n] [--workers 2]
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


def vk(p):
    a, b = tuple(p[0]), tuple(p[1])
    return (a, b) if a < b else (b, a)


def load_tasks():
    lib = json.load(open(os.path.join(TRACK, 'lib/P5.json')))
    arch = {}
    for src in lib['sources']:
        tag, path = src.split('=', 1)
        arch[tag] = json.load(open(os.path.join(TRACK, path)))['cores']
    tasks = []
    cdir = os.path.join(TRACK, 'lib/P5_certs_v2')
    for fn in sorted(os.listdir(cdir)):
        c = json.load(open(os.path.join(cdir, fn)))
        N = sorted(vk(p) for p in c.get('noncoincidences', []))
        if not N:
            continue
        s = c['source']
        E_all = sorted({vk(p) for p in arch[s['archive']][s['archive_index']]})
        tasks.append({'file': fn, 'E_all': E_all, 'N': N})
    return tasks


def worker(args):
    sys.dont_write_bytecode = True
    task, tests = args
    if TRACK not in sys.path:
        sys.path.insert(0, TRACK)
    import cclosure as CC
    P = 5
    out = {'file': task['file'], 'nN': len(task['N'])}
    E_all, N = task['E_all'], task['N']
    t0 = time.time()
    if 'T1' in tests:
        c, _ = CC.certify_comb(P, E_all, [], [], 4)
        out['T1_closes_without_N_pl4'] = c is not None
    if 'T1b' in tests:
        red = []
        for n in N:
            c, _ = CC.certify_comb(P, E_all, [], [q for q in N if q != n], 4)
            if c is not None:
                red.append(n)
        out['T1b_droppable'] = red
        c, _ = CC.certify_comb(P, E_all, [], N, 4)
        out['T1b_cert_N_closes_with_all_edges'] = c is not None
    if 'T2' in tests:
        for pl in (6, 10):
            c, u = CC.certify_comb(P, E_all, [], [], pl)
            out[f'T2_closes_without_N_pl{pl}'] = c is not None
    if 'T3' in tests:
        cases = []
        allclose = True
        for r in range(1, len(N) + 1):
            for S in itertools.combinations(N, r):
                rest = [q for q in N if q not in S]
                c, u = CC.certify_comb(P, E_all, list(S), rest, 4)
                ok = c is not None
                cases.append([[list(map(list, p)) for p in S], ok, (c['contradiction']['rule'] if ok else None)])
                if not ok:
                    allclose = False
                    break
            if not allclose:
                break
        out['T3_all_cases_close'] = allclose
        out['T3_cases'] = cases
    out['sec'] = round(time.time() - t0, 2)
    return out


def main():
    outp = sys.argv[1]
    tests = 'T1,T1b,T2,T3'
    limit = None
    workers = 2
    a = sys.argv[2:]
    if '--tests' in a:
        tests = a[a.index('--tests') + 1]
    if '--limit' in a:
        limit = int(a[a.index('--limit') + 1])
    if '--workers' in a:
        workers = int(a[a.index('--workers') + 1])
    tests = set(tests.split(','))
    tasks = load_tasks()
    done = set()
    if os.path.exists(outp):
        for line in open(outp):
            try:
                done.add(json.loads(line)['file'])
            except Exception:  # noqa: BLE001
                pass
    tasks = [t for t in tasks if t['file'] not in done]
    if limit:
        tasks = tasks[:limit]
    print(f'{len(tasks)} tasks, tests={sorted(tests)}', flush=True)
    import multiprocessing as mp
    ctx = mp.get_context('spawn')
    t0 = time.time()
    with ctx.Pool(workers) as pool, open(outp, 'a') as fh:
        for k, r in enumerate(pool.imap_unordered(worker, [(t, tests) for t in tasks])):
            fh.write(json.dumps(r) + '\n')
            fh.flush()
            if k % 10 == 0:
                print(f'[{time.time()-t0:7.1f}s] {k+1}/{len(tasks)} {r["file"]} {r["sec"]}s', flush=True)
    print('done', flush=True)


if __name__ == '__main__':
    main()
