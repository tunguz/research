#!/usr/bin/env python3
"""Positive control: delete one edge from a core and check that the same fixed-state LM machinery
drives the residual below region_real.TOL = 1e-20 when the reduced graph is realizable at the state.
Also reproduces the track's value for 4x11 core 0 at the 2m-edge corner (2/30^6 = 2.743e-9).
Usage: python control_dropedge.py out.json"""
import json, sys, time
from multiprocessing import Pool
import numpy as np
import edgefam as EF

if __name__ == '__main__':
    outf = sys.argv[1]
    t0 = time.time()
    out = {}
    path, m = EF.SRC['B8']
    cores = json.load(open(path))['cores']
    h = 1 / 26
    state = (0.9988358, h)          # core 43's 2m-edge minimiser location
    with Pool(2) as pool:
        for k in (43, 131):
            full = [tuple(map(tuple, e)) for e in cores[k]]
            for drop in range(0, len(full), 3):     # every third edge
                ed = full[:drop] + full[drop + 1:]
                ce, P = EF.compress(ed)
                jobs = [(P, ce, m, 'fixed', state, 2000 + s, 6000) for s in range(8)]
                res = sorted(pool.imap_unordered(EF.work, jobs), key=lambda r: r[1])
                out[f'B8:{k}:drop{drop}'] = {'best': res[0][1], 'n_below_TOL': int(sum(r[1] < 1e-20 for r in res)),
                                             'costs': [r[1] for r in res]}
                print(f'[{time.time()-t0:5.0f}s] core {k} minus edge {drop}: best {res[0][1]:.2e}, '
                      f'{out[f"B8:{k}:drop{drop}"]["n_below_TOL"]}/8 starts below 1e-20', flush=True)
                json.dump(out, open(outf, 'w'), indent=1)
        # reproduce 4x11 core 0 at the corner P11 (s=(1,1,1/30)) and P10 (s=(1,29/30,1/30))
        path, m = EF.SRC['P4B11']
        cores = json.load(open(path))['cores']
        ce, P = EF.compress([tuple(map(tuple, e)) for e in cores[0]])
        for st in ((1.0, 1 / 30), (29 / 30, 1 / 30), (1.0, 0.5), (0.5, 0.5)):
            jobs = [(P, ce, 15, 'fixed', st, 3000 + s, 6000) for s in range(8)]
            res = sorted(pool.imap_unordered(EF.work, jobs), key=lambda r: r[1])
            out[f'P4B11:0:fixed{st}'] = {'best': res[0][1], 'two_s3_6': 2 * st[1] ** 6}
            print(f'[{time.time()-t0:5.0f}s] 4x11 core 0 at s=(1,{st[0]:.4f},{st[1]:.4f}): best {res[0][1]:.4e} '
                  f'vs 2 s3^6 = {2 * st[1] ** 6:.4e}', flush=True)
            json.dump(out, open(outf, 'w'), indent=1)
