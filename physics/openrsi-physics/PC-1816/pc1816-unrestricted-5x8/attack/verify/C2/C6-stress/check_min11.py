#!/usr/bin/env python3
"""Spot check of the evidence histogram entry '11: 6': for the six reps the track
reports with conservative minimum 11, CaDiCaL must find a cover with <= 11 and
none with <= 10 (exact rational LP bounds are recorded alongside)."""
import json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import eis, c6lib as L
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
track = [json.loads(l) for l in open(os.path.join(ROOT, 'attack', 'povm', 'survivors', 'results', 'e57_six.jsonl'))]
R, B = eis.e57_library()
out = []
for t in track:
    if t['min_cons'] != 11:
        continue
    mm = L.config_masks(R, B, tuple(t['idx']))
    t0 = time.time()
    a, _ = L.sat_cover(mm, 729, 11)
    b, _ = L.sat_cover(mm, 729, 10)
    lpv, cert = L.lp_dual_certificate(mm, 729)
    rec = {'idx': t['idx'], 'sat_le11': a, 'sat_le10': b, 'exact_lp_bound': str(cert), 'time': round(time.time() - t0, 2)}
    print(rec, flush=True); out.append(rec)
json.dump(out, open(os.path.join(HERE, 'results', 'min11_check.json'), 'w'), indent=1)
