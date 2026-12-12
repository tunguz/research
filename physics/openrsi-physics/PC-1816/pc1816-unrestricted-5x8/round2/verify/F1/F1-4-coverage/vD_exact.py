#!/usr/bin/env python3
"""F1-4 audit, job D (exact bit/integer arithmetic only):
(a) the 72 word permutations of fl_common.symmetries() are automorphisms of the
    generator/word incidence (mask_g -> mask_{gen_perm g}), so images of closed sets
    are closed sets with permuted eligible generators;
(b) a small rational dual certificate for 'no 6-cover in the 3359-column pool':
    rationalised LP dual y (support 29 words), every column weight <= 1 exactly,
    total > 6;
(c) reproduction attempt of cegar_test1.json (3041 columns, min size 100) from the
    files that existed at 06:14:47.
Writes only into this folder."""
import os, sys, json, time, itertools
from fractions import Fraction
import numpy as np

LAND = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, LAND)
from fl_common import Setup, NW, bits_to_bool, bool_to_bits, popcount  # noqa


def main():
    t0 = time.time()
    S = Setup(); sym = S.symmetries()
    rep = {}
    # (a) automorphism check
    bad = 0
    for s in sym:
        for g in range(S.ng):
            if S.perm_mask(S.masks[g], s['word_perm']) != S.masks[s['gen_perm'][g]]:
                bad += 1
    rep['sym_order'] = len(sym)
    rep['sym_incidence_violations'] = bad
    rep['word_perms_distinct'] = len(set(tuple(s['word_perm'].tolist()) for s in sym))
    # (b) small rational certificate
    colbool = np.array([np.unpackbits(r)[:NW].astype(bool) for r in np.load(os.path.join(OUT, 'vA_pool3359.npz'))['packed']])
    y = np.load(os.path.join(OUT, 'vA_dual_y.npy'))
    sup = [int(w) for w in np.nonzero(y > 1e-9)[0]]
    best = None
    for den in (2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 28, 30, 36, 42, 48, 56, 60, 72, 84, 120, 168, 252, 360, 840, 2520):
        q = {w: Fraction(int(np.floor(y[w] * den + 1e-9)), den) for w in sup}
        # exact column weights
        wint = np.zeros(NW, dtype=np.int64)
        for w, f in q.items():
            wint[w] = f.numerator * (den // f.denominator)
        cs = colbool.astype(np.int64) @ wint
        tot = Fraction(int(wint.sum()), den)
        mx = Fraction(int(cs.max()), den)
        if mx > 0 and tot / mx > 6:
            best = {'den': den, 'total': str(tot), 'max_column_weight': str(mx), 'bound': str(tot / mx),
                    'weights': {str(w): str(f) for w, f in q.items() if f}, 'words': {str(w): list(S.words[w]) for w in sup}}
            break
    rep['dual_support_words'] = sup
    rep['dual_support_values'] = [float(y[w]) for w in sup]
    rep['small_rational_certificate'] = best
    # (c) cegar_test1 reproduction attempt
    def load(paths, ms):
        base = set()
        for p in paths:
            for r in np.load(p)['packed']:
                b = np.unpackbits(r)[:NW].astype(bool)
                if b.sum() >= ms:
                    base.add(bool_to_bits(b))
        return base
    cand = ['cols_I3', 'cols_d334', 'cols_seg0.3083']
    tries = {}
    for k in range(0, 4):
        for comb in itertools.combinations(cand, k):
            paths = [os.path.join(LAND, 'pool_big600.npz')] + [os.path.join(LAND, 'cols', c + '.npz') for c in comb]
            base = load(paths, 100)
            cols = set()
            for T in base:
                for s in sym:
                    cols.add(S.perm_mask(T, s['word_perm']))
            tries['+'.join(('pool_big600',) + comb)] = [len(base), len(cols)]
    rep['cegar_test1_reproduction_tries_(base,closed)'] = tries
    rep['time_s'] = round(time.time() - t0, 1)
    json.dump(rep, open(os.path.join(OUT, 'vD_exact.json'), 'w'), indent=1)
    print(json.dumps({k: v for k, v in rep.items() if k not in ('small_rational_certificate',)}, indent=0))
    print('cert', None if best is None else {k: best[k] for k in ('den', 'total', 'max_column_weight', 'bound')})


if __name__ == '__main__':
    main()
