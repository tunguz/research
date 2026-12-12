#!/usr/bin/env python3
"""Coverage-gap runs for claim C1 (track C3), read-only on the families folder.
Part A: W test (wset.max_lmin) for the two m=7 Fourier configurations that
        m7_batch.py left with unexcludable words at G=I and never W-tested.
Part B: a sample of the never-evaluated Z6c (order-6 cyclic sixth-root phase
        copies) configurations from cfg_eis.json, through run_eval.evaluate
        without column generation (W test + excludability only).
Output: data/gap_runs.jsonl in the C1-coverage folder.  Numerical (Clarabel)."""
import sys, os, json, time
sys.dont_write_bytecode = True
FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families'
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'gap_runs.jsonl')
sys.path.insert(0, FAM)
import warnings; warnings.filterwarnings('ignore')
import numpy as np
import fam_common as FC
import run_eval as RE
import wset


def done_names():
    if not os.path.exists(OUT):
        return set()
    return {json.loads(l)['name'] for l in open(OUT)}


def emit(rec):
    with open(OUT, 'a') as f:
        f.write(json.dumps(rec) + '\n')
    print(json.dumps(rec)[:400], flush=True)


def part_a():
    import povm_check as PC
    cfgs = {c['name']: c for c in json.load(open(os.path.join(FAM, 'data', 'cfg_queue2.json')))}
    cfgs.update({c['name']: c for c in json.load(open(os.path.join(FAM, 'data', 'cfg_mubF6.json')))})
    for nm in ['mubF6_s6:000|001|002|011|012|014', 'mubF6_s6:000|001|003|004|010|012']:
        if nm in done_names():
            continue
        t = time.time()
        al = FC.distinct_bases(RE.to_alice(cfgs[nm]['alice']))
        C = FC.Config(al)
        cone = PC.Cone(C, None)
        exc = RE.word_excludable(C, cone)
        nb = len(C.words)
        bad = [C.words[w] for w in range(nb) if not (exc >> w) & 1]
        rec = {'part': 'A', 'name': nm, 'm': C.m, 'unexcludable_at_I': len(bad), 'bad_words': [list(map(int, w)) for w in bad]}
        wr = wset.max_lmin(al, words=bad)
        rec['W_sub_status'] = wr.get('status'); rec['W_sub_tmax'] = wr.get('tmax')
        if wr.get('status') in ('optimal', 'optimal_inaccurate'):
            rec['W_sub_eig'] = wr.get('eig')
            wr2 = wset.max_lmin(al)
            rec['W_status'] = wr2.get('status'); rec['W_tmax'] = wr2.get('tmax'); rec['W_eig'] = wr2.get('eig')
        # cross-check the subset SDP with SCS
        try:
            wr3 = wset.max_lmin(al, solver='SCS', words=bad)
            rec['W_sub_status_SCS'] = wr3.get('status'); rec['W_sub_tmax_SCS'] = wr3.get('tmax')
        except Exception as e:
            rec['W_sub_status_SCS'] = 'error ' + repr(e)
        rec['time'] = round(time.time() - t, 1)
        emit(rec)


def part_b(names):
    cfgs = {c['name']: c for c in json.load(open(os.path.join(FAM, 'data', 'cfg_eis.json')))}
    opts = {'cg': False, 'milp_if_lp': -1}
    for nm in names:
        if nm in done_names():
            continue
        t = time.time()
        rec = RE.evaluate((nm, cfgs[nm]['alice'], opts))
        rec['part'] = 'B'
        rec['wall'] = round(time.time() - t, 1)
        for k in ('W_G',):
            rec.pop(k, None)
        emit(rec)


if __name__ == '__main__':
    part_a()
    if len(sys.argv) > 1:
        part_b(json.load(open(sys.argv[1])))
