#!/usr/bin/env python3
"""Build explicit Bob bases realising a cover found by the evaluator and check
pseudo-telepathy by brute force over ALL deterministic strategies."""
import itertools
import sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from evaluator import Config, perp, normalize, is_orth
from cover import milp_min_cover, popcount
import library_sweep as LS

rng = np.random.default_rng(7)


def realise(C, kind, data):
    if kind in ('ii', 'iii'):
        return [normalize(v) for v in data]
    if kind == 'iv':
        r = data[0]
        # generic vector in r^perp
        z = rng.normal(size=3) + 1j * rng.normal(size=3)
        v2 = normalize(z - np.vdot(r, z) * r)
        return [r, v2, perp(r, v2)]
    if kind == 'v':
        return [normalize(v) for v in data]
        a = None
        # v1 in a1^perp parametrised by t; v2 = perp(v1, a2); v3 = perp(v1, v2); need <a3, v3> = 0
        p, q = np.linalg.svd(a[0].conj()[None, :])[2][1:]
        from scipy.optimize import least_squares
        def f(t):
            v1 = normalize(p + (t[0] + 1j * t[1]) * q)
            v2 = perp(v1, a[1]); v3 = perp(v1, v2)
            z = np.vdot(a[2], v3)
            return [z.real, z.imag]
        for _ in range(50):
            sol = least_squares(f, rng.normal(size=2))
            if np.linalg.norm(sol.fun) < 1e-12:
                t = sol.x
                v1 = normalize(p + (t[0] + 1j * t[1]) * q)
                v2 = perp(v1, a[1]); v3 = perp(v1, v2)
                return [v1, v2, v3]
        raise RuntimeError('could not realise free basis')


def brute_force_classical(alice, bob, tol=1e-9):
    """Return a winning deterministic strategy (word, bob answers) or None."""
    for w in itertools.product(*[range(len(A)) for A in alice]):
        ans = []
        for B in bob:
            ok = [b for b, v in enumerate(B) if all(abs(np.vdot(alice[x][w[x]], v)) > tol for x in range(len(alice)))]
            if not ok:
                break
            ans.append(ok[0])
        else:
            return w, ans
    return None


def main():
    lib = sys.argv[1]
    idx = tuple(int(t) for t in sys.argv[2].split(','))
    LS.init(lib)
    alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
    for B in alice:
        print('Alice basis', [np.round(v, 3) for v in B])
    C = Config(alice)
    ms = C.candidate_masks(include_free='realizable')
    k, chosen = milp_min_cover(list(ms), len(C.words))
    print('claimed min', k)
    bob = []
    for m in chosen:
        kind, data = ms[m]
        B = realise(C, kind, data)
        for u, v in itertools.combinations(B, 2):
            assert abs(np.vdot(u, v)) < 1e-9
        real_mask = 0
        for i, w in enumerate(C.words):
            if all(any(is_orth(C.alice[x][w[x]], v) for x in range(C.m)) for v in B):
                real_mask |= 1 << i
        print(kind, 'claimed', popcount(m), 'explicit', popcount(real_mask), 'contains', (real_mask | m) == real_mask)
        bob.append(B)
    r = brute_force_classical(C.alice, bob)
    print('classical strategy:', r)


if __name__ == '__main__':
    main()
