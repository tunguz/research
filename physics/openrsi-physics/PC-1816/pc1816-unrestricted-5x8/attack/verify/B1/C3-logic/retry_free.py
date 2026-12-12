#!/usr/bin/env python3
"""Retry the distinct-ray cores WITHOUT the distinct-ray assumption using the phase-fixed algebraic
pass that the original pipeline skipped for them (P5_run2_pf ran with --skip-done after the
distinct-ray certificates had been written).  Any certificate found is written to THIS folder only.
usage: retry_free.py BUDGET CORE [CORE ...]
"""
import json
import os
import sys
import time

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
CERTIFY = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'exact', 'certify'))
sys.path.insert(0, CERTIFY)
import exact_engine as E  # noqa: E402

STATE = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'nonmax', 'results', 'cegar_B8_state.json'))

if __name__ == '__main__':
    budget = float(sys.argv[1])
    cores = json.load(open(STATE))['cores']
    for k in map(int, sys.argv[2:]):
        edges = [tuple(map(tuple, e)) for e in cores[k]]
        t0 = time.time()
        cert, cl = E.certify_combinatorial(5, edges, False)
        how = 'combinatorial' if cert is not None else None
        if cert is None:
            cert = E.certify_algebraic(5, edges, cl, max_D=10, time_limit=60.0, deadline=time.time() + budget,
                                       phase_fix=True)
            E.PHASE_FIX[0] = False
            how = 'algebraic-pf' if cert is not None else 'none'
        print(json.dumps({'core': k, 'result': how, 'seconds': round(time.time() - t0, 1)}), flush=True)
        if cert is not None:
            cert['source'] = {'tag': 'P5', 'core_index': k}
            with open(os.path.join(HERE, f'retry_P5_core{k:03d}.json'), 'w') as f:
                json.dump(cert, f)
