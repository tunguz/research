#!/usr/bin/env python3
"""NUMERICAL (SDP pricing): fractional cover over all Bob POVMs at Phi_3 for
every unblocked 6-subset with index % 2 == PART (run PART=0 and PART=1 in
parallel).  Appends JSON lines to OUT.  Usage: python -B povm_cg_all.py PART OUT"""
import json, sys, time, io, contextlib
from pathlib import Path
import numpy as np
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE)); sys.path.insert(0, str(HERE.parents[3] / 'search'))
import indep_unblocked6 as I
import povm_check as PC
part, out = int(sys.argv[1]), sys.argv[2]
res = json.load(open(HERE / 'indep_unblocked6_results.json'))
rays, bm, Bz = I.build_library()
perm = I.lib_check_order(rays, bm, HERE.parents[3] / 'attack' / 'povm' / 'verify' / 'lib_check_results.json')
bases = [bm[perm[k]] for k in range(22)]
with open(out, 'a') as fh:
    for n, r in enumerate(res['records']):
        if n % 2 != part:
            continue
        alice = [[np.conj(I.to_c(rays[i]) / np.linalg.norm(I.to_c(rays[i]))) for i in bases[x]] for x in r['alice']]
        t = time.time()
        buf = io.StringIO()
        try:
            with contextlib.redirect_stdout(buf):
                tstar, done = PC.column_generation(alice, verbose=True, max_iter=60, node_limit=400_000)
            rec = {'alice': r['alice'], 'cg': float(tstar), 'converged': bool(done)}
        except RuntimeError as e:
            rec = {'alice': r['alice'], 'error': str(e)}
        rec['iters'] = buf.getvalue().count('iter')
        rec['seconds'] = round(time.time() - t, 1)
        fh.write(json.dumps(rec) + '\n'); fh.flush()
