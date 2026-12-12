#!/usr/bin/env python3
"""Margins (c8_lib max-margin separation SDP) of every single Alice word at a
state: s ~ 0 <=> the word is excludable by some Bob POVM; certified s > 0 <=>
not excludable.  STATE is I, W (stored W point) or a diagonal 'd1,d2,d3'.
Usage: python -B check_words.py NAME STATE OUTJSON"""
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c8_lib as L  # noqa: E402


def main():
    nm, state, outp = sys.argv[1], sys.argv[2], sys.argv[3]
    al = L.load_cfg(nm)
    if state == 'I':
        G = np.eye(3, dtype=complex)
    elif state == 'W':
        G = L.wpoint_G(L.load_res(nm))
    else:
        G = np.diag([float(x) for x in state.split(',')]).astype(complex)
        G = 3 * G / np.trace(G).real
    gens = L.Gens(al, G)
    ms = [gens.margin(gens.E_of([w])) for w in range(len(gens.words))]
    bad = [(w, s) for w, (s, c) in enumerate(ms) if c and s > 1e-6]
    out = {'name': nm, 'state': state, 'n_words': len(ms), 'n_certified_unexcludable': len(bad), 'unexcludable': bad,
           'max_margin': max(s for s, _ in ms)}
    json.dump(out, open(outp, 'w'), indent=1)
    print(json.dumps(out)[:1500])


if __name__ == '__main__':
    main()
