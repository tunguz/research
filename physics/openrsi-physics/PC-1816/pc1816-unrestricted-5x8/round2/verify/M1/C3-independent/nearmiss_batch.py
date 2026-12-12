#!/usr/bin/env python3
"""Verifier C3: run nearmiss.py (staged bounded continuation + unbounded polish) on every provisional core whose
best attempt in num_recheck ended in the interior of the box (ratio < 1090) with max residual < 1e-4.
SHARD=i/n env var splits the list.  Writes nearmiss_<label>_k<start>_r1096.json per core."""
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
os.chdir(HERE)
import nearmiss
recs = []
for f in ['num_prov_shard0.json', 'num_prov_shard1.json']:
    recs += json.load(open(f))['records']
flag = sorted([r for r in recs if r['ratio_at_best'] < 1090 and r['best_maxres'] < 1e-4], key=lambda r: r['label'])
sh = os.environ.get('SHARD')
if sh:
    i, n = map(int, sh.split('/'))
    flag = flag[i::n]
for r in flag:
    out = f"nearmiss_{r['label']}_k{r['start_index']}_r1096.json"
    if os.path.exists(out):
        continue
    sys.argv = ['nearmiss.py', r['label'], str(r['start_index']), '1096.6331584', '12']
    nearmiss.main()
