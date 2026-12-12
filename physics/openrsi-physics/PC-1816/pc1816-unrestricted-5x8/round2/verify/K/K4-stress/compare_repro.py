#!/usr/bin/env python3
"""K4-stress: compare the re-run (repro/results/*.json) with the track's archived results."""
import json
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ORIG = os.path.join(HERE, '..', '..', '..', 'state', 'constant', 'results')


def flat(x, pre=''):
    out = {}
    if isinstance(x, dict):
        for k, v in x.items():
            out.update(flat(v, pre + '/' + str(k)))
    elif isinstance(x, list):
        for i, v in enumerate(x):
            out.update(flat(v, pre + '[%d]' % i))
    else:
        out[pre] = x
    return out


def compare(name, skip=('seconds',)):
    a = json.load(open(os.path.join(ORIG, name)))
    b = json.load(open(os.path.join(HERE, 'repro', 'results', name)))
    fa, fb = flat(a), flat(b)
    keys = set(fa) | set(fb)
    diffs = []
    maxrel = 0.0
    for k in sorted(keys):
        if any(sk in k for sk in skip):
            continue
        va, vb = fa.get(k, '<missing>'), fb.get(k, '<missing>')
        if isinstance(va, (int, float)) and isinstance(vb, (int, float)) and not isinstance(va, bool):
            rel = abs(va - vb) / max(1e-300, abs(va), abs(vb))
            maxrel = max(maxrel, rel)
            if rel > 1e-12:
                diffs.append((k, va, vb))
        elif va != vb:
            diffs.append((k, va, vb))
    return dict(file=name, n_values=len(keys), n_differences=len(diffs), max_rel_numeric_diff=maxrel,
                first_differences=diffs[:20])


def main():
    out = {}
    for name in ('bounds.json', 'recheck_A.json'):
        try:
            out[name] = compare(name)
        except FileNotFoundError as e:
            out[name] = dict(error=str(e))
        print(json.dumps(out[name], default=str)[:1500])
    json.dump(out, open(os.path.join(HERE, 'results', 'compare_repro.json'), 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
