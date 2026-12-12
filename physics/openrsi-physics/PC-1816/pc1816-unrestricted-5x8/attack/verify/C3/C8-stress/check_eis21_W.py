#!/usr/bin/env python3
"""eis21_23:S5 state checks with the independent max-margin separation SDP.
  * at G = I: which words are robustly NOT excludable (margin s > 0, certified)
  * at the stored W point (trace-3 normalised): margin of every word
    (s ~ 0 means excludable / on the boundary)
  * the W point's eigenvalues and lambda_min with trace-1 normalisation.
Usage: python -B check_eis21_W.py OUTJSON"""
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c8_lib as L  # noqa: E402


def main():
    outp = sys.argv[1]
    nm = 'eis21_23:S5'
    al = L.load_cfg(nm)
    r = L.load_res(nm)
    GW = L.wpoint_G(r)
    out = {'name': nm, 'W_eig_trace1': sorted((np.linalg.eigvalsh(GW / 3)).tolist())}
    for lab, G in (('I', np.eye(3)), ('W', GW)):
        gens = L.Gens(al, G)
        ms = []
        for w in range(len(gens.words)):
            s, cert = gens.margin(gens.E_of([w]))
            ms.append((w, s, cert))
        bad = [(w, s) for w, s, c in ms if c and s > 1e-6]
        out[lab] = {'n_words': len(ms), 'n_certified_unexcludable': len(bad), 'unexcludable': bad,
                    'max_margin': max(s for _, s, _ in ms), 'min_margin': min(s for _, s, _ in ms)}
        print(lab, {k: v for k, v in out[lab].items()}, flush=True)
    json.dump(out, open(outp, 'w'), indent=1)


if __name__ == '__main__':
    main()
