import json, itertools, time, sys
import numpy as np
import geom as g
import feas
d = json.load(open('uniq_groups.json'))
groups = d['groups']
t0 = time.time()
inc = {}   # incompatible pairs
nsdp = 0
for a, b in itertools.combinations(range(7), 2):
    for u in groups[a]:
        for v in groups[b]:
            Ls, Ps = g.eligible([u, v])
            if Ps: nsdp += 1
            f = feas.feasible([u, v])
            if not f:
                inc.setdefault(u, set()).add(v); inc.setdefault(v, set()).add(u)
    print('groups', a, b, 'done %.0fs' % (time.time() - t0), 'sdp so far', nsdp, flush=True)
json.dump({str(k): sorted(v) for k, v in inc.items()}, open('incompat_pairs.json', 'w'))
# 7-partite clique search
order = sorted(range(7), key=lambda k: len(groups[k]))
best = []
def rec(level, chosen):
    global best
    if len(chosen) > len(best):
        best = list(chosen)
    if level == 7:
        return True
    k = order[level]
    for w in groups[k]:
        if all(w in inc.get(c, ()) for c in chosen):
            chosen.append(w)
            if rec(level + 1, chosen):
                return True
            chosen.pop()
    return False
found = rec(0, [])
print('7-clique found:', found, 'best size', len(best), [g.WORDS[w] for w in best])
json.dump({'found': found, 'clique': best, 'words': [g.WORDS[w] for w in best]}, open('clique_result.json', 'w'))
