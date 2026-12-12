#!/usr/bin/env python3
"""Stress scan with the exact uniform weights (common denominator 2088):
 (a) every column (all sizes, not only >= 300) stored in all 43 cols/cols_*.npz files,
 (b) every closed-set orbit representative with >= 600 words (closed_600.npz, 6533 orbits),
     joined with the W_A test records of pool600_wtest.jsonl,
 (c) the 27 representatives in pool_big600.npz.
Reports the maximum weight, and every set with weight > 1 together with its W_A status.
Independent of fl_common (imports only indep_pool_cert in this folder)."""
import glob
import json
import os
import sys
from collections import Counter
from fractions import Fraction

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_pool_cert as IP  # noqa: E402

LAND = IP.LAND
NW = IP.NW


def main():
    out = sys.argv[1]
    y = IP.load_weights()
    den = 2088
    yi = np.array([int(v * den) for v in y], dtype=np.int64)
    assert int(yi.sum()) == 7 * den
    rec = {}
    # (a) all CG columns
    per_file = {}
    allmax = 0
    for f in sorted(glob.glob(os.path.join(LAND, 'cols', 'cols_*.npz'))):
        d = np.load(f)
        M = np.unpackbits(d['packed'], axis=1)[:, :NW].astype(np.int64)
        cw = M @ yi
        sz = M.sum(axis=1)
        per_file[os.path.basename(f)] = {'ncols': int(M.shape[0]), 'min_size': int(sz.min()), 'max_size': int(sz.max()),
                                         'max_weight': str(Fraction(int(cw.max()), den)),
                                         'n_gt_1': int((cw > den).sum()), 'n_eq_1': int((cw == den).sum())}
        allmax = max(allmax, int(cw.max()))
    rec['cg_columns_all_files'] = per_file
    rec['cg_columns_max_weight'] = str(Fraction(allmax, den))
    # (b) closed >= 600 orbits
    d = np.load(os.path.join(LAND, 'closed_600.npz'))
    M = np.unpackbits(d['packed'], axis=1)[:, :NW].astype(np.int64)
    cw = M @ yi
    wt = {}
    for line in open(os.path.join(LAND, 'pool600_wtest.jsonl')):
        r = json.loads(line)
        wt[r['i']] = r
    rec['closed600_n'] = int(M.shape[0])
    rec['closed600_sizes_check'] = bool((M.sum(axis=1) == d['sizes']).all())
    rec['closed600_max_weight'] = str(Fraction(int(cw.max()), den))
    gt = np.nonzero(cw > den)[0]
    rec['closed600_n_gt_1'] = int(len(gt))
    rec['closed600_gt1_by_meetsW'] = dict(Counter(str(wt[int(i)].get('meetsW')) for i in gt))
    rec['closed600_gt1_undecided'] = [{'i': int(i), 'size': int(d['sizes'][i]), 'weight': str(Fraction(int(cw[i]), den)),
                                       'status': wt[int(i)].get('status')} for i in gt if wt[int(i)].get('meetsW') is None]
    rec['closed600_gt1_meetsW_true'] = [{'i': int(i), 'size': int(d['sizes'][i]), 'weight': str(Fraction(int(cw[i]), den))}
                                        for i in gt if wt[int(i)].get('meetsW') is True]
    und = [i for i in wt if wt[i].get('meetsW') is None]
    rec['closed600_undecided_all'] = [{'i': int(i), 'size': int(d['sizes'][i]), 'weight': str(Fraction(int(cw[i]), den)),
                                       'status': wt[i].get('status')} for i in und]
    top = np.argsort(-cw)[:15]
    rec['closed600_top_weights'] = [{'i': int(i), 'size': int(d['sizes'][i]), 'weight': str(Fraction(int(cw[i]), den)),
                                     'meetsW': wt[int(i)].get('meetsW'), 'status': wt[int(i)].get('status')} for i in top]
    # (c) pool_big600
    d2 = np.load(os.path.join(LAND, 'pool_big600.npz'))
    M2 = np.unpackbits(d2['packed'], axis=1)[:, :NW].astype(np.int64)
    cw2 = M2 @ yi
    # match each to closed_600 index
    keys = {np.packbits(M[i].astype(bool)).tobytes(): i for i in range(M.shape[0])}
    match = [keys.get(np.packbits(M2[j].astype(bool)).tobytes()) for j in range(M2.shape[0])]
    rec['pool_big600'] = [{'closed600_i': None if m is None else int(m), 'size': int(M2[j].sum()),
                           'weight': str(Fraction(int(cw2[j]), den)),
                           'meetsW': None if m is None else wt[int(m)].get('meetsW'),
                           'status': None if m is None else wt[int(m)].get('status')} for j, m in enumerate(match)]
    json.dump(rec, open(out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in rec.items() if k not in ('cg_columns_all_files',)}, indent=1))


if __name__ == '__main__':
    main()
