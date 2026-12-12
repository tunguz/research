#!/usr/bin/env python3
"""Negative control for realizable_soundness.py: inject single bugs into a copy
of Astra's find_obstruction (in memory only) and check that the exact
realizable-configuration test detects each one (a contradiction or a false
derived fact on some realizable configuration).  The original must pass.

Usage: mutation_control.py N_PER_FAMILY SEED OUT_JSON
"""
import json
import random
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import realizable_soundness as rs  # noqa: E402

src = (rs.FOLLOWUP / 'check_metric_power_cores.py').read_text()
fsrc = src[src.index('def find_obstruction'):src.index('def main')]
fsrc = fsrc.replace('            return None\n',
                    "            return {'rule': None, 'orthogonal': orthogonal, 'parallel': parallel}\n")

MUTANTS = {
    'original': [],
    'transfer_sign': [('add_orthogonal(a, c, q - k)', 'add_orthogonal(a, c, q + k)')],
    'chain_sign': [('add_parallel(a, c, k + shift)', 'add_parallel(a, c, k - shift)')],
    'cp_sign': [('add_parallel(a, d, p - m)', 'add_parallel(a, d, m - p)')],
    'cp_no_independence': [('if (distinct_rays and m == n) or orthogonal[b, c]:', 'if True:')],
    'cp_distinct_any_j': [('if (distinct_rays and m == n) or orthogonal[b, c]:',
                           'if distinct_rays or orthogonal[b, c]:')],
    'parallel_inverse_sign': [('parallel[b, a].add(-k)', 'parallel[b, a].add(k)')],
    'setting_power_0': [('add_orthogonal(a, b, 1)\n', 'add_orthogonal(a, b, 0)\n')],
}


def build(muts):
    s = fsrc
    for old, new in muts:
        assert s.count(old) == 1, old
        s = s.replace(old, new)
    ns = {}
    exec('from collections import defaultdict\nfrom itertools import combinations, product\n' + s, ns)
    return ns['find_obstruction']


def detect(fn, K, settings, L=4):
    P = len(settings)
    X = {(s, i): settings[s][i] for s in range(P) for i in range(3)}
    edges = [[list(a), list(b)] for a in X for b in X
             if a < b and a[0] != b[0] and rs.herm(X[a], X[b]) == rs.Z]
    Kp = rs.powers(K, L)
    distinct = rs.all_distinct(list(X.values()))
    found = []
    for dmode in ([False, True] if distinct else [False]):
        r = fn(P, edges, L, dmode)
        if r['rule'] is not None:
            found.append(('contradiction', dmode))
            continue
        for (a, b), ms in r['orthogonal'].items():
            for m in ms:
                if rs.herm(X[a], rs.matvec(Kp[m], X[b])) != rs.Z:
                    found.append(('falseO', dmode)); break
        for (a, b), ks in r['parallel'].items():
            for k in ks:
                if not rs.iszero(rs.cross(X[a], rs.matvec(Kp[k], X[b]))):
                    found.append(('falseP', dmode)); break
    return found


def main():
    n = int(sys.argv[1]); seed = int(sys.argv[2]); outp = sys.argv[3]
    rng = random.Random(seed)
    configs = []
    for kind in ('gen', 'diag', 'I'):
        for P in (3, 4, 5):
            for coinc in (False, True):
                for _ in range(n):
                    cfg = rs.gen_config(rng, P, kind, coinc)
                    if cfg is not None:
                        configs.append(cfg)
    KI = rs.int_bases_KI(2)
    for P in (4, 5):
        for _ in range(n):
            while True:
                Bs = rng.sample(KI, P)
                if len({v for B in Bs for v in B}) == 3 * P:
                    break
            configs.append((rs.ident(), [[[(c, 0) for c in v] for v in B] for B in Bs]))
    out = {'configs': len(configs)}
    for name, muts in MUTANTS.items():
        fn = build(muts)
        det = 0
        for K, settings in configs:
            if detect(fn, K, settings):
                det += 1
        out[name] = det
        print(name, 'configs where a violation is detected:', det, '/', len(configs), flush=True)
    json.dump(out, open(outp, 'w'), indent=1)


if __name__ == '__main__':
    main()
