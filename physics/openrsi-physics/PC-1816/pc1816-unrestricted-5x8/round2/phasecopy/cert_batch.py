#!/usr/bin/env python3
"""Exact 'dead' (one unexcludable word at G = I) and 'wempty' certificates for
every class of the scan (data/scan_*.jsonl) that is dead at I / has W empty
numerically.  W-emptiness SDPs use the cut words of the scan; if that fails,
the cut loop is rerun with more words.  Writes certs/dead_<class>.json and
certs/wempty_<class>.json; log lines to stdout.
Usage: cert_batch.py PART NPARTS
"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common as CM  # noqa: E402
import cert_gen as CG  # noqa: E402
import fastcone as FCN  # noqa: E402
import scan as SC  # noqa: E402
from evaluator import Config  # noqa: E402


def main():
    part, nparts = int(sys.argv[1]), int(sys.argv[2])
    recs = {}
    for p in (0, 1):
        for l in open(os.path.join(CM.HERE, 'data', 'scan_%d.jsonl' % p)):
            r = json.loads(l)
            recs[r['class']] = r
    classes = {c['class']: c for c in json.load(open(os.path.join(CM.HERE, 'data', 'z6c_classes.json')))}
    todo = sorted(k for k, r in recs.items() if r['unexcludable_at_I'] > 0)
    # new m=7 classes first
    def new(c):
        return not c['evaluated_monomial_equiv'] and not c['evaluated_unitary_equiv']
    todo = sorted(todo, key=lambda k: (0 if new(classes[k]) else 1, k))[part::nparts]
    for k in todo:
        r, c = recs[k], classes[k]
        t0 = time.time()
        EC = CG.ExactClass(c['seed'], c['gen'])
        C = Config(EC.al)
        hdr = CG.class_header(EC)
        hdr.update({'class': k, 'rep': c['rep'], 'members': c['members']})
        # ---- dead word at I
        pd = os.path.join(CM.HERE, 'certs', 'dead_c%03d.json' % k)
        if not os.path.exists(pd):
            bad = SC.check_at(C, None)
            got = None
            for w in bad[:12]:
                cert, info = CG.certify(EC, [C.words[w]], at_I=True)
                if cert is not None:
                    got = {'kind': 'dead', **hdr, 'word': cert['words'][0], 'H': cert['H'][0], 'den': cert['den'],
                           'eps': cert['eps'], 'n_unexcludable_numerical': len(bad)}
                    break
            if got:
                json.dump(got, open(pd, 'w'))
            print(k, c['rep'], 'dead cert', bool(got), '%.1fs' % (time.time() - t0), flush=True)
        # ---- W empty
        wc = r.get('W_cut', {})
        pw = os.path.join(CM.HERE, 'certs', 'wempty_c%03d.json' % k)
        if wc.get('W') == 'empty' and not os.path.exists(pw):
            words = [C.words[w] for w in wc['cut_words']]
            cert, info = CG.certify(EC, words, at_I=False)
            tries = 0
            while cert is None and tries < 2:
                tries += 1
                rng = np.random.default_rng(tries)
                extra = SC.W_cutting(EC.al, C, list(wc['cut_words']) + SC.check_at(C, None), add_per_round=120)
                if extra.get('W') == 'empty':
                    words = [C.words[w] for w in extra['cut_words']]
                    cert, info = CG.certify(EC, words, at_I=False)
            if cert is not None:
                json.dump({'kind': 'wempty', **hdr, 'words': cert['words'], 'H': cert['H'], 'den': cert['den'],
                           'eps': cert['eps']}, open(pw, 'w'))
            print(k, c['rep'], 'wempty cert', cert is not None, info.get('status'), info.get('eps'),
                  'words', len(words), '%.1fs' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
