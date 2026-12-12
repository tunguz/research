#!/usr/bin/env python3
"""Characterize the words used by the soundness half of the track's enc_test.py (same sampling code,
same RNG sequence, no CNF calls): for each tested word, does it contain an e-edge between two of
its vertices, and does ANY semantically valid group exclude it?  The greedy loop of enc_test stops
only when no valid group excludes any remaining word, so the tested words are expected to be
unexcludable by every group (and, since T1(u) is always valid, edge-free).
"""
import argparse
import itertools
import json
import random
import sys

COINC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
sys.path.insert(0, COINC)
import cmodel as M  # noqa: E402
from pysat.solvers import Solver  # noqa: E402

ap = argparse.ArgumentParser()
ap.add_argument('--P', type=int, default=4)
ap.add_argument('--samples', type=int, default=1000)
ap.add_argument('--seed', type=int, default=21)
a = ap.parse_args()
P = a.P
rng = random.Random(a.seed)
clauses, pool, info = M.build(P, 1, coinc=True, card=False, word_selectors=True)
rclauses, rpool, rinfo = M.build(P, 1, coinc=True, card=False, q6=True)
rules = [c for c, t in zip(rclauses, rinfo['tags']) if t in ('R1', 'R2', 'R3', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5', 'Q6')]
cross = info['cross']
evar = {p: pool.id(('e',) + p) for p in cross}
cvar = {p: pool.id(('c',) + p) for p in cross}
gvar = {}
for u, g in info['g1'].items():
    gvar[(u,)] = g
for k, g in info['g2'].items():
    gvar[tuple(k)] = g
for k, g in info['g3'].items():
    gvar[tuple(k)] = g
rs = Solver(name='cadical195', bootstrap_with=rules)
st = {'samples': 0, 'sound_words': 0, 'with_internal_edge': 0, 'excludable_by_some_valid_group': 0,
      'samples_full_cover': 0}
while st['samples'] < a.samples:
    rs.set_phases([(v if rng.random() < 0.35 else -v) for v in evar.values()]
                  + [(v if rng.random() < 0.15 else -v) for v in cvar.values()])
    forced = rng.sample(cross, rng.randint(0, 3))
    if not rs.solve(assumptions=[cvar[p] for p in forced]):
        continue
    model = set(l for l in rs.get_model() if l > 0)
    E = [p for p in cross if evar[p] in model]
    C = [p for p in cross if cvar[p] in model]
    cfg = M.Config(P, E, C)
    cand = [g for g in gvar if cfg.group_valid(list(g))]
    words = [tuple(t) for t in itertools.product(range(3), repeat=P)]
    unc = set(words)
    chosen = []
    excl = {g: {t for t in words if cfg.excluded([(x, t[x]) for x in range(P)], list(g))} for g in cand}
    while unc:
        best = max(cand, key=lambda g: (len(excl[g] & unc), rng.random()))
        if not excl[best] & unc:
            break
        chosen.append(best)
        unc -= excl[best]
    st['samples'] += 1
    if not unc:
        st['samples_full_cover'] += 1
    Es = {frozenset(p) for p in E}
    for t in rng.sample(sorted(unc), min(4, len(unc))):
        word = [(x, t[x]) for x in range(P)]
        st['sound_words'] += 1
        if any(frozenset((u, w)) in Es for u, w in itertools.combinations(word, 2)):
            st['with_internal_edge'] += 1
        if any(t in excl[g] for g in cand):
            st['excludable_by_some_valid_group'] += 1
print(json.dumps(st))
