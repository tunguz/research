#!/usr/bin/env python3
"""Independent scope check: rebuild the 4,942 assigned configurations directly
from round-one source files, compare with track N's jobs.json, and check that
the 4,870 certified (lib, idx) are distinct, inside the scope, and have the
claimed per-library counts.  Also merge the two exact-check parts."""
import json, os, glob
from collections import Counter
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
SV = os.path.join(ROOT, 'attack/povm/survivors/results')
SR = os.path.join(ROOT, 'search/results')
HERE = os.path.dirname(os.path.abspath(__file__))
def jl(p):
    return [json.loads(l) for l in open(p) if l.strip()]
src = {}
src['e57_six'] = [('e57', tuple(i)) for i in json.load(open(os.path.join(SV, 'e57_six_reps.json')))['reps']]
src['five_C2'] = [(l, tuple(i)) for l, i in json.load(open(os.path.join(SV, 'jobs_5x8_cg.json')))]
src['near5'] = [(r[0], tuple(r[1])) for p in ('povm_cg_part1.jsonl', 'povm_cg_part2.jsonl') for r in jl(os.path.join(SR, p))]
for lib in ('u12', 'real2', 'gauss2'):
    src['ext6_' + lib] = [(l, tuple(i)) for l, i in json.load(open(os.path.join(SV, 'jobs_cg_ext6_%s.json' % lib)))]
out = {'source_sizes': {k: len(v) for k, v in src.items()},
       'source_distinct': {k: len(set(v)) for k, v in src.items()}}
allk = [k for v in src.values() for k in v]
scope = set(allk)
out['sum_sizes'] = len(allk); out['scope_distinct'] = len(scope)
# pairwise overlaps
names = list(src)
out['overlaps'] = {a + '|' + b: len(set(src[a]) & set(src[b])) for i, a in enumerate(names) for b in names[i+1:]}
jobs = json.load(open(os.path.join(ROOT, 'round2/anystate/results/jobs.json')))
jk = set((j['lib'], tuple(j['idx'])) for j in jobs)
out['jobs_len'] = len(jobs); out['jobs_equal_scope'] = (jk == scope)
out['scope_by_lib_m'] = {'%s_%d' % k: v for k, v in Counter((l, len(i)) for l, i in scope).items()}
certs = json.load(open(os.path.join(ROOT, 'round2/anystate/results/wcerts.json')))['certificates']
ck = [(c['lib'], tuple(c['idx'])) for c in certs]
out['certs'] = len(ck); out['certs_distinct'] = len(set(ck))
out['certs_in_scope'] = sum(k in scope for k in set(ck))
out['certs_by_lib_m'] = {'%s_%d' % k: v for k, v in Counter((l, len(i)) for l, i in set(ck)).items()}
out['certs_sorted_idx'] = all(list(i) == sorted(i) for _, i in ck)
# merge exact results
res = []
for p in sorted(glob.glob(os.path.join(HERE, 'indep_part*.json'))):
    res += json.load(open(p))['results']
out['exact_checked'] = len(res)
out['exact_valid'] = sum(r['valid'] for r in res)
for key in ('hermitian', 'words_ok', 'idx_ok', 'sum_pd_leading', 'sum_pd_allminors', 'A_u', 'B_u', 'A_conj', 'B_conj'):
    out['count_' + key] = sum(bool(r[key]) for r in res)
out['exact_checked_indices_complete'] = sorted(r['i'] for r in res) == list(range(len(certs)))
out['valid_by_lib_m'] = {'%s_%d' % k: v for k, v in Counter((r['lib'], len(r['idx'])) for r in res if r['valid']).items()}
out['invalid'] = [r for r in res if not r['valid']]
out['nwords_hist'] = {str(k): v for k, v in sorted(Counter(r['nwords'] for r in res).items())}
print(json.dumps(out, indent=1))
json.dump(out, open(os.path.join(HERE, 'scope_and_merge.json'), 'w'), indent=1)
