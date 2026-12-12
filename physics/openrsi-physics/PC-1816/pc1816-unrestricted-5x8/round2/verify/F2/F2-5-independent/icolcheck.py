"""Which iteration does a stored mu come from?  For each stored run file, compute the max
mu-weight of the stored columns (word sets).  A final-iteration restricted-LP dual has every
stored column of weight <= 1; a mu from an earlier iteration typically has stored columns
(added later) of weight > 1.  Pure combinatorics, no oracle.
usage: icolcheck.py OUTJSON file1 file2 ...
"""
import json
import sys

out = {}
for f in sys.argv[2:]:
    d = json.load(open(f))
    mu = {int(k): float(v) for k, v in d['mu'].items()}
    ws = list(mu)
    best = 0.0
    nheavy = 0
    for h in d['cols']:
        c = int(h, 16)
        wt = sum(mu[w] for w in ws if (c >> w) & 1)
        best = max(best, wt)
        if wt > 1 + 1e-7:
            nheavy += 1
    out[f.split('/')[-1]] = {'n_cols': len(d['cols']), 'max_col_weight': best, 'n_cols_weight_gt_1': nheavy,
                             'mu_sum': sum(mu.values()), 'stored_best_lb': d.get('best_lb'), 'stored_best_cap': d.get('best_cap')}
json.dump(out, open(sys.argv[1], 'w'), indent=1)
print(json.dumps(out, indent=1))
