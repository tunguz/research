#!/usr/bin/env python3
"""Diagnostic: try the B1 engine with a larger budget/degree on provisional cores of a loop state."""
import json, sys, time
import m1util as U
import exact_engine as E
st = json.load(open(sys.argv[1]))
idx = [int(x) for x in sys.argv[2].split(',')]
maxD, pfD, budget = int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5])
for k in idx:
    C = U.edges_from_json(st['provisional'][k]['blocked'])
    t = time.time()
    cert = E.certify(st['P'], C, allow_distinct=True, max_D=maxD, budget=budget, time_limit=120, pf_max_D=pfD, verbose=True)
    print('prov', k, len(C), 'edges ->', None if cert is None else (cert['method'], cert.get('positivstellensatz', {}).get('degree')), f'{time.time()-t:.0f}s', flush=True)
    if cert is not None:
        json.dump(cert, open(f'logs/deep_cert_prov{k}.json', 'w'))
