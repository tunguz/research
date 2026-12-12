#!/usr/bin/env python3
"""[VERIFIER COPY, instrumented to count disjoint-T3 (dw-route) exclusions; logic unchanged]
Cross-check of the coverage encoding of cmodel.build against the class-level semantics
cmodel.Config (track M2).  The UNSAT claim needs completeness: every configuration that covers all
words under the semantics must satisfy the CNF.

Samples (E, C) from the rule clauses only (random phases, random forced coincidences), picks Bob
groups by a randomized greedy cover over ALL semantically valid groups (T1 at every vertex, T2 on
every edge, T3 on every triple of pairwise recorded-orthogonal classes, including anchors in one
setting), then:
  complete : CNF (no cardinality) with e, c and group variables fixed must be SAT;
  sound    : after removing a group whose removal breaks semantic coverage, the CNF must be UNSAT.
usage: enc_test.py [--P 4] [--samples 300] [--seed 3]
"""
import argparse
import itertools
import json
import os
import random
import sys

HERE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from indep_enc import Sem as MySem
sys.path.insert(0, HERE)
import cmodel as M  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--samples', type=int, default=300)
    ap.add_argument('--seed', type=int, default=3)
    ap.add_argument('--out', default=None)
    a = ap.parse_args()
    from pysat.solvers import Solver
    P = a.P
    rng = random.Random(a.seed)
    clauses, pool, info = M.build(P, 1, coinc=True, card=False, word_selectors=True)
    rclauses, rpool, rinfo = M.build(P, 1, coinc=True, card=False, q6=True)
    assert all(rpool.obj2id[k] == pool.obj2id[k] for k in rpool.obj2id if k[0] in ('e', 'c'))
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
    full = Solver(name='cadical195', bootstrap_with=clauses)
    rs = Solver(name='cadical195', bootstrap_with=rules)
    stats = {'samples': 0, 'complete_ok': 0, 'complete_fail': 0, 'sound_tests': 0, 'sound_ok': 0, 'sound_fail': 0,
             'with_coincidence': 0, 'same_setting_T3_used': 0, 'groups_total': 0, 'fail_examples': []}
    V = M.verts(P)
    while stats['samples'] < a.samples:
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
        ms = MySem(P, [tuple(map(tuple, p)) for p in E], [tuple(map(tuple, p)) for p in C])
        for scope, gl in (('chosen', chosen), ('all_valid', cand)):
            for g in gl:
                if len(g) != 3:
                    continue
                gcl = {ms.cls[a] for a in g}
                for t in words:
                    w = [(x, t[x]) for x in range(P)]
                    if ms.excluded(w, g) and not any(ms.cls[n] in gcl for n in w):
                        stats['dw_' + scope] = stats.get('dw_' + scope, 0) + 1
                        if any(all(n[0] == q[0] for n in w if ms.r(q, n)) for q in g):
                            stats['dw_same_' + scope] = stats.get('dw_same_' + scope, 0) + 1
        stats['samples'] += 1
        if C:
            stats['with_coincidence'] += 1
        stats['groups_total'] += len(chosen)
        if any(len(g) == 3 and len({v[0] for v in g}) < 3 for g in chosen):
            stats['same_setting_T3_used'] += 1
        if any(len(cfg.members[r]) > 1 for g in chosen for r in {cfg.cls[v] for v in g}):
            stats['group_on_merged_class'] = stats.get('group_on_merged_class', 0) + 1
        fixed = [evar[p] if p in set(E) else -evar[p] for p in cross]
        fixed += [cvar[p] if p in set(C) else -cvar[p] for p in cross]
        gfix = [gvar[g] if g in chosen else -gvar[g] for g in gvar]
        req = {t: pool.id(('req', t)) for t in words}
        # word-by-word: excluded under the semantics  <=>  CNF SAT when only that word is required
        sem_cov = [t for t in words if t not in unc]
        r = full.solve(assumptions=fixed + gfix + [req[t] for t in sem_cov])      # completeness, all at once
        if r:
            stats['complete_ok'] += 1
        else:
            stats['complete_fail'] += 1
            if len(stats['fail_examples']) < 5:
                stats['fail_examples'].append({'E': E, 'C': C, 'groups': chosen, 'kind': 'complete'})
        for t in rng.sample(sorted(unc), min(4, len(unc))):                       # soundness, single words
            r2 = full.solve(assumptions=fixed + gfix + [req[t]])
            stats['sound_tests'] += 1
            if not r2:
                stats['sound_ok'] += 1
            else:
                stats['sound_fail'] += 1
                if len(stats['fail_examples']) < 5:
                    stats['fail_examples'].append({'E': E, 'C': C, 'groups': chosen, 'word': t, 'kind': 'sound'})
        stats['words_covered_total'] = stats.get('words_covered_total', 0) + len(sem_cov)
    print(json.dumps({k: v for k, v in stats.items() if k != 'fail_examples'}))
    if stats['fail_examples']:
        print('FAIL EXAMPLE', json.dumps(stats['fail_examples'][0], default=str)[:2000])
    if a.out:
        json.dump(stats, open(a.out, 'w'), default=str, indent=1)


if __name__ == '__main__':
    main()
