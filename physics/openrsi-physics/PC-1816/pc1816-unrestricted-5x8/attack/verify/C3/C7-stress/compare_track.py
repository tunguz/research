"""Map the track's word indexing to mine (via rays) and compare the track's
reproduced 7-cover masks with the exact exclusion sets of my explicit settings."""
import json, sys
import numpy as np
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families')
import fam_common as FC, run_eval as RE
import geom as g
cf = {c['name']: c for c in json.load(open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families/data/cfg_queue1.json'))}
C = FC.Config(FC.distinct_bases(RE.to_alice(cf['mubF6_s6:000|001|002|003|004|005']['alice'])))
def same(a, b): return abs(abs(np.vdot(a, b)) - 1) < 1e-8
slotmap = {}
for s, a in enumerate(C.rays):
    k = [i for i, b in enumerate(g.RAYS_N) if same(a, b)]
    assert len(k) == 1
    slotmap[C.slot[s]] = g.SLOTS[k[0]]
xmap = {}
for (x, o), (x2, o2) in slotmap.items():
    assert xmap.setdefault(x, x2) == x2
wmap = []
for w in C.words:
    w2 = [None] * 7
    for x, o in enumerate(w):
        x2, o2 = slotmap[(x, o)]
        w2[x2] = o2
    wmap.append(g.WINDEX[tuple(w2)])
r = json.load(open('repro_cgsym_mubF6_s6_000-001-002-003-004-005.json'))
mine = [set(e) for e in json.load(open('uniq_groups.json'))['excl']]
for h in r['cover_masks_hex']:
    m = int(h, 16)
    S = {wmap[i] for i in range(len(C.words)) if (m >> i) & 1}
    match = [k for k, e in enumerate(mine) if e == S]
    print('track cover set size', len(S), 'equals my setting #', match)
mu = np.array(r['last_mu'])
sup = [wmap[i] for i in range(len(mu)) if mu[i] > 1e-9]
print('track final dual: sum %.6f, support %d, distinct values' % (mu.sum(), len(sup)), sorted(set(np.round(mu[mu > 1e-9], 6)))[:10])
