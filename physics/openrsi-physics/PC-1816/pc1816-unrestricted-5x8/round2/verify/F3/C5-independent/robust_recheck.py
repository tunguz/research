#!/usr/bin/env python3
"""Robustness: re-check, with a stricter certification threshold (margin > 1e-6 instead of
1e-9), every point whose smallest pair margin in pair_results.jsonl is below 1e-6; report the
largest clique of pairs certified at 1e-6 versus T(m)."""
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pairnnls as P

def main():
    res = [json.loads(l) for l in open(os.path.join(HERE, 'pair_results.jsonl'))]
    sel = {(r['name'], r['point']) for r in res if r['min_margin'] is not None and r['min_margin'] < 1e-6}
    specs = P.load_specs()
    recs = [r for r in P.load_records() if (r['name'], r['point']) in sel]
    seen = set(); out = []
    for r in recs:
        if (r['name'], r['point']) in seen:
            continue
        seen.add((r['name'], r['point']))
        B = P.bases_of(specs[r['name']])
        x = P.check_record((r, B, 1e-6))
        out.append({k: x[k] for k in ('name', 'point', 'target', 'claimed_indep_lb', 'size', 'pairs', 'pairs_certified', 'certified_clique', 'min_margin')})
        print(out[-1], flush=True)
    json.dump({'threshold': 1e-6, 'points': out, 'all_above_target': all(o['certified_clique'] > o['target'] for o in out),
               'min_gap': min(o['certified_clique'] - o['target'] for o in out) if out else None},
              open(os.path.join(HERE, 'robust_recheck.json'), 'w'), indent=1)

if __name__ == '__main__':
    os.environ['OMP_NUM_THREADS'] = '1'
    main()
