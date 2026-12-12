#!/usr/bin/env python3
"""Phase 4 (implementation sanity test, numerical): sample structured random
orthonormal Bob bases (built from Alice directions, special lines and random
points of planes) and check that each exclusion mask (computed numerically,
tol 1e-9) is contained in one of my maximal conservative candidate masks.
Also compares my maximal-mask families with the track's evaluator families
as exact bitset sets on a subset of orbits (cross-implementation check)."""
import cmath
import itertools
import json
import os
import random
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c6_check import build_library, config_masks, maximal, perp as eperp, rkey, HERE, TRACK  # noqa

RAYS, BASES = build_library()
W = cmath.exp(2j * cmath.pi / 3)


def tc(v):
    u = np.array([a + b * W for a, b in v], dtype=complex)
    return u / np.linalg.norm(u)


def nperp(a, b):
    c = np.conj(np.cross(a, b))
    n = np.linalg.norm(c)
    return None if n < 1e-10 else c / n


def rand_in_plane(a, rng):      # random unit vector orthogonal to a
    _, _, vh = np.linalg.svd(a.conj()[None, :])
    p, q = vh[1].conj(), vh[2].conj()
    z = rng.normal(size=2) + 1j * rng.normal(size=2)
    v = z[0] * p + z[1] * q
    return v / np.linalg.norm(v)


def main():
    rng = np.random.default_rng(12345)
    R = [json.loads(l) for l in open(os.path.join(HERE, 'phase2_eval.jsonl'))]
    pick = [tuple(r['idx']) for r in R if r['claim']['min_cons'] <= 11] + \
        [tuple(r['idx']) for r in random.Random(7).sample(R, 6)]
    report = {'random_test': [], 'track_family_compare': []}
    for conf in pick:
        real, free, nw, st = config_masks(RAYS, BASES, conf)
        allm = maximal(real | free)
        alice = [[tc(RAYS[i]) for i in BASES[b]] for b in conf]
        words = list(itertools.product(range(3), repeat=len(conf)))
        fix = [[sum(1 << i for i, w in enumerate(words) if w[x] == o) for o in range(3)] for x in range(len(conf))]
        slots = [(x, o, alice[x][o]) for x in range(len(conf)) for o in range(3)]
        dirs = []
        for _, _, a in slots:
            if not any(abs(abs(np.vdot(a, d)) - 1) < 1e-9 for d in dirs):
                dirs.append(a)
        specials = []
        for a, b in itertools.combinations(dirs, 2):
            s = nperp(a, b)
            if s is not None and not any(abs(abs(np.vdot(s, t)) - 1) < 1e-9 for t in specials):
                specials.append(s)

        def H(v):
            h = 0
            for x, o, a in slots:
                if abs(np.vdot(a, v)) < 1e-9:
                    h |= fix[x][o]
            return h
        nsamp = nonempty = viol = 0
        for t in range(4000):
            kind = t % 5
            if kind == 0:     # b1 random in a-perp, b2 = perp(b1, a'), b3
                a = dirs[rng.integers(len(dirs))]; a2 = dirs[rng.integers(len(dirs))]
                b1 = rand_in_plane(a, rng); b2 = nperp(b1, a2)
            elif kind == 1:   # b1 special, b2 random in b1-perp
                b1 = specials[rng.integers(len(specials))]; b2 = rand_in_plane(b1, rng)
            elif kind == 2:   # b1 special, b2 = perp(b1, a)
                b1 = specials[rng.integers(len(specials))]; b2 = nperp(b1, dirs[rng.integers(len(dirs))])
            elif kind == 3:   # b1 special, b2 = perp(b1, special)
                b1 = specials[rng.integers(len(specials))]; b2 = nperp(b1, specials[rng.integers(len(specials))])
            else:             # b1 random in a-perp, b2 random in b1-perp
                b1 = rand_in_plane(dirs[rng.integers(len(dirs))], rng); b2 = rand_in_plane(b1, rng)
            if b2 is None:
                continue
            b3 = nperp(b1, b2)
            if b3 is None:
                continue
            nsamp += 1
            mk = H(b1) & H(b2) & H(b3)
            if not mk:
                continue
            nonempty += 1
            if not any((mk | o) == o for o in allm):
                viol += 1
        rec = {'idx': list(conf), 'samples': nsamp, 'nonempty_masks': nonempty, 'not_dominated': viol}
        report['random_test'].append(rec)
        print(rec, flush=True)
    # cross-implementation comparison with the track's evaluator (exact bitset sets)
    try:
        sys.path.insert(0, os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'search')))
        import library_sweep as LS
        from evaluator import Config
        from cover import maximal_masks
        LS.init('e57')
        allidx = [tuple(r['idx']) for r in R]
        for conf in allidx:
            C = Config([[LS.RAYS[i] for i in LS.BASES[b]] for b in conf])
            theirs = set(maximal_masks(list(C.candidate_masks(include_free=True))))
            real, free, nw, st = config_masks(RAYS, BASES, conf)
            mine = set(maximal(real | free))
            report['track_family_compare'].append({'idx': list(conf), 'identical': mine == theirs,
                                                   'mine': len(mine), 'theirs': len(theirs)})
        n_ident = sum(r['identical'] for r in report['track_family_compare'])
        print('identical maximal families:', n_ident, 'of', len(report['track_family_compare']), flush=True)
    except Exception as e:
        report['track_family_compare_error'] = repr(e)
        print('compare error', e)
    json.dump(report, open(os.path.join(HERE, 'phase4_random_domination.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
