#!/usr/bin/env python3
"""N1 audit, bookkeeping part (read-only on track N files).

Checks:
  * wcerts.json: number of certificates, duplicates (as ordered idx and as
    idx sets), every (lib, idx) is one of the 4,942 assigned jobs (jobs.json),
    counts by (lib, m) and by source;
  * consistency with classify.jsonl (W label) and wcert_log.jsonl;
  * the 72 configurations without a certificate are exactly the jobs whose
    classification is not 'empty';
  * statistics of the certificates (number of words, denominators, entry size).
Output: bookkeeping.json in this folder.
"""
import json
import os
from collections import Counter
from fractions import Fraction

AN = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate'
OUT = os.path.dirname(os.path.abspath(__file__))


def jl(p):
    return [json.loads(l) for l in open(p) if l.strip()]


def main():
    res = {}
    data = json.load(open(os.path.join(AN, 'results/wcerts.json')))
    certs = data['certificates'] if isinstance(data, dict) else data
    res['wcerts_top_keys'] = list(data.keys()) if isinstance(data, dict) else 'list'
    res['n_certs'] = len(certs)
    keys = [(c['lib'], tuple(c['idx'])) for c in certs]
    keys_set = [(c['lib'], tuple(sorted(c['idx']))) for c in certs]
    res['dup_ordered'] = len(keys) - len(set(keys))
    res['dup_as_sets'] = len(keys_set) - len(set(keys_set))
    res['idx_sorted_all'] = all(list(c['idx']) == sorted(c['idx']) for c in certs)
    jobs = json.load(open(os.path.join(AN, 'results/jobs.json')))
    res['n_jobs'] = len(jobs)
    jk = {(j['lib'], tuple(j['idx'])): j for j in jobs}
    res['jobs_dups'] = len(jobs) - len(jk)
    res['jobs_by_source'] = dict(Counter(j['source'] for j in jobs))
    res['jobs_by_lib_m'] = {'%s_%d' % k: v for k, v in sorted(Counter((j['lib'], j['m']) for j in jobs).items())}
    notin = [k for k in keys if k not in jk]
    res['certs_not_in_jobs'] = [[k[0], list(k[1])] for k in notin][:20]
    res['n_certs_not_in_jobs'] = len(notin)
    res['certs_by_lib_m'] = {'%s_%d' % k: v for k, v in sorted(Counter((k[0], len(k[1])) for k in keys).items())}
    res['certs_by_source'] = dict(Counter(jk[k]['source'] for k in keys if k in jk))
    # classification
    cl = jl(os.path.join(AN, 'results/classify.jsonl'))
    res['n_classify_lines'] = len(cl)
    clk = {}
    for r in cl:
        clk.setdefault((r['lib'], tuple(r['idx'])), []).append(r.get('W'))
    res['classify_W_counts'] = dict(Counter(v[-1] for v in clk.values()))
    res['classify_multi'] = sum(1 for v in clk.values() if len(v) > 1)
    res['classify_conflicting'] = [[k[0], list(k[1]), v] for k, v in clk.items() if len(set(v)) > 1][:10]
    res['jobs_missing_in_classify'] = sum(1 for k in jk if k not in clk)
    cert_W = Counter(clk.get(k, ['missing'])[-1] for k in keys)
    res['classify_label_of_certified'] = dict(cert_W)
    certified = set(keys)
    uncert = [k for k in jk if k not in certified]
    res['n_uncertified_jobs'] = len(uncert)
    res['uncertified_classify_labels'] = dict(Counter(clk.get(k, ['missing'])[-1] for k in uncert))
    res['uncertified_by_lib_m'] = {'%s_%d' % k: v for k, v in sorted(Counter((k[0], len(k[1])) for k in uncert).items())}
    res['empty_but_uncertified'] = [[k[0], list(k[1])] for k in uncert if clk.get(k, [''])[-1] == 'empty']
    # certificate statistics
    nw = Counter()
    dens = Counter()
    maxent = Fraction(0)
    for c in certs:
        nw[len(c['words'])] += 1
        dmax = 1
        for H in c['H']:
            for row in H:
                for p, q in row:
                    for t in (p, q):
                        f = Fraction(t)
                        dmax = max(dmax, f.denominator)
                        maxent = max(maxent, abs(f))
        dens[dmax] += 1
    res['nwords_hist'] = {str(k): v for k, v in sorted(nw.items())}
    res['maxden_hist'] = {str(k): v for k, v in sorted(dens.items())}
    res['max_abs_component'] = float(maxent)
    res['n_with_3_words'] = nw.get(3, 0)
    # wcert_log consistency
    lg = jl(os.path.join(AN, 'results/wcert_log.jsonl'))
    ok = set((r['lib'], tuple(r['idx'])) for r in lg if r.get('ok'))
    res['wcert_log_ok'] = len(ok)
    res['certs_not_in_log_ok'] = sum(1 for k in keys if k not in ok)
    res['log_ok_not_in_certs'] = len(ok - certified)
    json.dump(res, open(os.path.join(OUT, 'bookkeeping.json'), 'w'), indent=1)
    for k, v in res.items():
        print(k, ':', v)


if __name__ == '__main__':
    main()
