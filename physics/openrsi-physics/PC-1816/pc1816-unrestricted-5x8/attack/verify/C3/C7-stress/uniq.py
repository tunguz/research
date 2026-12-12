import json, itertools, time
import numpy as np
import geom as g
import feas
from exact_cover import settings, ip, ZERO
S = settings()
excl = []
for name, els in S:
    Z = [{i for i, r in enumerate(g.RAYS) if ip(u, r) == ZERO} for u, _ in els]
    ex = set(wi for wi, ws in enumerate(g.WORD_SLOTS) if all(z & ws for z in Z))
    excl.append(ex)
cnt = {}
for k, ex in enumerate(excl):
    for w in ex: cnt.setdefault(w, []).append(k)
groups = [[w for w in excl[k] if cnt[w] == [k]] for k in range(7)]
print('unique per setting', [len(x) for x in groups])
# sanity: each setting's own exclusion set feasible under my oracle
t=time.time()
for k in range(7):
    print(S[k][0], 'oracle feasible for full exclusion set:', feas.feasible(sorted(excl[k])))
print('%.1fs'%(time.time()-t))
json.dump({'groups': groups, 'excl': [sorted(e) for e in excl]}, open('uniq_groups.json','w'))
