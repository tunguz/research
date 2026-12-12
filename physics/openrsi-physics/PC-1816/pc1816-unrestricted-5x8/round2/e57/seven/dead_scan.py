#!/usr/bin/env python3
"""Unexcludable ('dead') Alice words at G = I for library configurations.

For every word (one ray per Alice basis) decide numerically whether
I in sum_x PSD(a_x^perp), via the box-normalised dual of wordsdp.py
(v < -TOL_DEAD  <=>  dead).  Depth-first over the bases with prefix pruning:
if a partial word is excludable, so is every completion (the cone only
grows), so all 3^(m-depth) completions are counted excludable without a
solve.  Values in [-1e-5, -TOL_DEAD] (near the boundary) are counted and
reported.  Numerical classification only; dead words are certified exactly
by exact_certs.py.
Usage: dead_scan.py JOBS.json OUT.jsonl [procs]
JOBS: JSON list of [lib, [basis indices]]."""
import json
import os
import sys
import time
from multiprocessing import Pool

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, 'search'))
TOL_DEAD = 1e-7
_S = {}


def setup(lib):
    import warnings
    warnings.filterwarnings('ignore')
    import library_sweep as LS
    import wordsdp as WS
    if _S.get('lib') != lib:
        LS.init(lib)
        _S['lib'] = lib
        _S['T'] = WS.RayTable(LS.RAYS)
        _S['cache'] = {}
        _S['bases'] = list(LS.BASES)
    return _S


def scan(lib, idx, keep=30):
    S = setup(lib)
    T, cache = S['T'], S['cache']
    bases = [S['bases'][b] for b in idx]
    m = len(bases)
    st = {'calls': 0, 'excl': 0, 'near': 0, 'nonsolved': 0}
    dead = []

    def val(rays):
        key = frozenset(rays)
        if key in cache:
            return cache[key]
        st['calls'] += 1
        v, h, status = T.value(list(key))
        if status != 'Solved':
            st['nonsolved'] += 1
        cache[key] = v
        return v

    def rec(x, rays, word):
        if x > 0:
            v = val(rays)
            if -1e-5 <= v < -TOL_DEAD:
                st['near'] += 1
            if v >= -TOL_DEAD:
                st['excl'] += 3 ** (m - x)
                return
            if x == m:
                dead.append((v, list(word)))
                return
        for o in range(3):
            rec(x + 1, rays + [bases[x][o]], word + [o])

    rec(0, [], [])
    dead.sort()
    nw = 3 ** m
    assert st['excl'] + len(dead) == nw
    return {'lib': lib, 'idx': list(idx), 'n_words': nw, 'n_dead': len(dead),
            'dead_examples': [[w, v] for v, w in dead[:keep]],
            'min_dead_value': dead[0][0] if dead else None,
            'max_dead_value': dead[-1][0] if dead else None,
            'near_boundary_prefixes': st['near'], 'sdp_calls': st['calls'], 'nonsolved': st['nonsolved']}


def job(arg):
    lib, idx = arg
    t = time.time()
    try:
        r = scan(lib, idx)
        r['err'] = None
    except Exception:
        import traceback
        r = {'lib': lib, 'idx': list(idx), 'err': traceback.format_exc()[-800:]}
    r['time'] = time.time() - t
    return r


def main():
    jobsf, out = sys.argv[1], sys.argv[2]
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    jobs = [(l, tuple(i)) for l, i in json.load(open(jobsf))]
    done = set()
    if os.path.exists(out):
        for line in open(out):
            r = json.loads(line)
            if not r.get('err'):
                done.add((r['lib'], tuple(r['idx'])))
    todo = [j for j in jobs if j not in done]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(out, 'a') as f, Pool(procs) as P:
        for n, r in enumerate(P.imap(job, todo, chunksize=4)):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'], 'dead', r.get('n_dead'),
                  'min', r.get('min_dead_value'), 'calls', r.get('sdp_calls'), 'near', r.get('near_boundary_prefixes'),
                  (r.get('err') or '')[:200], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
