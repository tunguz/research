#!/usr/bin/env python3
"""Reproduce the track's B1_closure_contradiction fields with B1's own closure (exact_engine.Closure,
imported read-only from round one, not from track M1), at power limits 4 (as claimed) and 8.
Writes b1_reproduce.json."""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'attack', 'exact', 'certify'))
import exact_engine as EE  # noqa: E402

TRACK = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'steered', 'exact5x8'))
FILES = ['sat_witness_P5B3_d.json', 'sat_witness_P5B8_d.json', 'sat_witness_P6B7_d.json',
         'sat_witness_P7B6_d.json', 'sat_witness_P5B8.json']


def main():
    out = []
    for fn in FILES:
        d = json.load(open(os.path.join(TRACK, fn)))
        for idx, w in enumerate(d['witnesses']):
            if 'model_edges' not in w:
                continue
            rec = {'file': fn, 'witness': idx, 'track': w['B1_closure_contradiction']}
            for PL in (4, 8):
                for g, key in (('cover', 'cover_edges'), ('model_graph', 'model_edges')):
                    E = [(tuple(u), tuple(v)) for u, v in w[key]]
                    for dist in (False, True):
                        cl = EE.Closure(d['P'], E, distinct_rays=dist, power_limit=PL)
                        c = cl.saturate(max_rounds=500)
                        rec[f'PL{PL}_{g}_{"distinct" if dist else "no_distinct"}'] = c is not None
            rec['PL4_matches_track'] = all(rec[f'PL4_{k}'] == v for k, v in w['B1_closure_contradiction'].items())
            out.append(rec)
            print(json.dumps(rec), flush=True)
    json.dump(out, open(os.path.join(HERE, 'b1_reproduce.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
