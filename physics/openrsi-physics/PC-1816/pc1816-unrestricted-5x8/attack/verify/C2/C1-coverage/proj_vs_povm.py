#!/usr/bin/env python3
"""Consistency test: every realizable projective Bob basis is a POVM, so
   fractional POVM cover  <=  fractional cover by REALIZABLE projective bases.
For orbits whose recorded POVM lower bound exceeds the CONSERVATIVE
projective LP (which also counts possibly unrealizable free triples), compute
the projective LP with free triples kept only when an orthonormal basis
v_i _|_ a_i is found numerically (evaluator.free_basis), and report any
orbit where  POVM lb > realizable projective LP  (an inconsistency).
Also record, for each realizable free triple, whether the track's cone SDP
declares the corresponding generator set feasible (a direct false-negative
test of the oracle on known POVMs).
Usage: proj_vs_povm.py --out X.jsonl IDX1 IDX2 ...   (IDX like 1,2,3,4,5,6)"""
import argparse
import json
import os
import sys
import time
import warnings

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
SURV = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'povm', 'survivors'))
sys.path.insert(0, SURV)
from common import alice_from, Config, maximal_masks, lp_cover_bound, projective_masks, PC  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', required=True)
    ap.add_argument('idx', nargs='+')
    args = ap.parse_args()
    cg = {tuple(r['idx']): r for r in map(json.loads, open(os.path.join(SURV, 'results', 'cg_e57_six.jsonl')))}
    with open(args.out, 'a') as f:
        for s in args.idx:
            idx = tuple(int(t) for t in s.split(','))
            t0 = time.time()
            C = Config(alice_from('e57', idx))
            nb = len(C.words)
            ms, st = projective_masks(C, realizable=True)
            mm = maximal_masks(list(ms))
            lp_real = lp_cover_bound(mm, nb)
            # oracle test on realizable free bases kept
            cone = PC.Cone(C, None)
            nfree = 0; neg = 0
            for m, (k, v) in ms.items():
                if k != 'v':
                    continue
                nfree += 1
                E = 0
                for g, gm in enumerate(cone.masks):
                    if (gm & m) == m:
                        E |= 1 << g
                if not cone.feasible(E):
                    neg += 1
            rec = {'idx': list(idx), 'povm_lb_recorded': cg[idx]['lb'], 'lp_real_projective': lp_real,
                   'free_stats': st, 'realizable_free_masks_tested': nfree,
                   'oracle_says_infeasible_on_realizable_free_basis': neg,
                   'INCONSISTENT': cg[idx]['lb'] > lp_real + 1e-6, 'time': round(time.time() - t0, 1)}
            f.write(json.dumps(rec) + '\n'); f.flush()
            print(json.dumps(rec), flush=True)


if __name__ == '__main__':
    main()
