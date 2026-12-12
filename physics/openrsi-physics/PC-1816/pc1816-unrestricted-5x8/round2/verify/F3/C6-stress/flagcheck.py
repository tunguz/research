"""Independent check of the flagged point (mubF6_s6:000|001|002|004|010|011, D210_t0.10):
the 9-word set of flag_indep_*_s7.json must be pairwise certified incompatible at the
G of the near-I record; plus a stronger greedy search with the independent pair test."""
import json, itertools, sys, os, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pairverify as PV
F3 = PV.F3
name = 'mubF6_s6:000|001|002|004|010|011'
rec = None
for l in open(F3 + '/data/points2_near.jsonl'):
    r = json.loads(l)
    if r['name'] == name and r['point'] == 'D210_t0.10':
        rec = r
G = np.array([[complex(*z) for z in row] for row in rec['G']]); G = (G + G.conj().T) / 2; G = 3 * G / np.trace(G).real
print('G eig', np.linalg.eigvalsh(G) / 3)
d = json.load(open(F3 + '/data/flag_indep_mubF6_s6_000-001-002-004-010-011_D210_t0.10_s7.json'))
al = PV.build_from_name(name)
words = list(itertools.product(*[range(3) for _ in al]))
S = d['indep_set']
res = []
for i, j in itertools.combinations(S, 2):
    rw = [al[x][o] for x, o in enumerate(words[i])]; rs = [al[x][o] for x, o in enumerate(words[j])]
    lines, planes = PV.pair_cone(rw, rs)
    st, info = PV.separate(G, lines, planes)
    res.append((i, j, st, info.get('certified_trZpG') if info else None))
ncert = sum(1 for x in res if x[2] == 'certified')
print('flag set size', len(S), 'pairs', len(res), 'certified', ncert, 'worst margin', max(x[3] for x in res if x[2] == 'certified'))
out = {'flag_set': S, 'pairs': len(res), 'certified': ncert, 'non_certified': [x for x in res if x[2] != 'certified']}
# extra greedy search with the independent test (time-capped), seeded from the flag set
rng = np.random.default_rng(11)
cache = {}
def inc(i, j):
    k = (min(i, j), max(i, j))
    if k not in cache:
        rw = [al[x][o] for x, o in enumerate(words[i])]; rs = [al[x][o] for x, o in enumerate(words[j])]
        lines, planes = PV.pair_cone(rw, rs)
        cache[k] = PV.separate(G, lines, planes)[0] == 'certified'
    return cache[k]
best = list(S); t0 = time.time(); tries = 0
while time.time() - t0 < float(sys.argv[1] if len(sys.argv) > 1 else 120):
    tries += 1
    # randomized greedy from a random subset of the flag set
    keep = [w for w in S if rng.random() < 0.6]
    cur = list(keep)
    for w in rng.permutation(len(words)):
        w = int(w)
        if w in cur: continue
        if all(inc(w, s) for s in cur):
            cur.append(w)
    if len(cur) > len(best):
        best = cur
        print('improved to', len(best), 'after', tries, 'tries', round(time.time() - t0, 1), 's', flush=True)
out.update({'extra_greedy_best': len(best), 'extra_greedy_set': best, 'tries': tries, 'pair_tests': len(cache)})
print('extra greedy best', len(best), 'tries', tries)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'flagcheck.json'), 'w'), indent=1)
