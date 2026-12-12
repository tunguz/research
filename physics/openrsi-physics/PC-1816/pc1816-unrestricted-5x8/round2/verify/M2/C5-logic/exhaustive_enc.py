#!/usr/bin/env python3
"""Adversarial re-test of claim C5 (track M2): coverage encoding of cmodel.build vs class semantics.

Stronger than enc_test.py: for every sampled rule-consistent (E, C) it checks EVERY group variable
individually (validity) and, for every valid group, EVERY word (exclusion), against
  (i)  cmodel.Config (the track's semantics) and
  (ii) an independent re-implementation of the semantics written here from the model text.
Exclusion by a set of groups is an OR in both the CNF (served[u] is an OR over groups) and the
semantics, so per-group agreement implies agreement for every group set; a few random multi-group
sets are also checked directly.
Samplers: 'rand' (enc_test-like), 'dup' (a duplicated setting), 'chain' (a class over 3-4
settings), 'dense' (many forced coincidences), 'zero' (all c = 0).
Optionally (--noq6) the sampler omits Q6, to measure whether agreement depends on Q6.
"""
import argparse
import itertools
import json
import os
import random
import sys
import time

COINC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
sys.path.insert(0, COINC)
import cmodel as M  # noqa: E402
from pysat.solvers import Solver  # noqa: E402


class MySem:
    """Independent class-level semantics (written from the model definition in results.json)."""

    def __init__(self, P, E, C):
        self.P = P
        V = [(x, i) for x in range(P) for i in range(3)]
        adj = {v: set() for v in V}
        for a, b in C:
            adj[tuple(a)].add(tuple(b))
            adj[tuple(b)].add(tuple(a))
        cls = {}
        k = 0
        for v in V:
            if v in cls:
                continue
            stack = [v]
            cls[v] = k
            while stack:
                w = stack.pop()
                for z in adj[w]:
                    if z not in cls:
                        cls[z] = k
                        stack.append(z)
            k += 1
        self.cls = cls
        self.E = {frozenset((tuple(a), tuple(b))) for a, b in E}
        rec = set()
        for p in self.E:
            a, b = tuple(p)
            if a[0] != b[0]:
                rec.add((cls[a], cls[b]))
                rec.add((cls[b], cls[a]))
        self.rec = rec

    def valid(self, g):
        if len(g) == 1:
            return True
        if len(g) == 2:
            u, v = g
            return u[0] != v[0] and frozenset((u, v)) in self.E
        a, b, c = (self.cls[t] for t in g)
        if len({a, b, c}) < 3:
            return False
        return (a, b) in self.rec and (a, c) in self.rec and (b, c) in self.rec

    def excluded(self, word, g):
        wc = {self.cls[n] for n in word}
        outcomes = []                     # zero-class sets
        for a in g:
            ca = self.cls[a]
            outcomes.append({cb for (x, cb) in self.rec if x == ca})
        if len(g) == 1:
            outcomes += [{self.cls[g[0]]}] * 2
        elif len(g) == 2:
            outcomes.append({self.cls[g[0]], self.cls[g[1]]})
        return all(z & wc for z in outcomes)


def q6_violated(E, C):
    Es = {frozenset(map(tuple, p)) for p in E}
    Cs = {frozenset(map(tuple, p)) for p in C}
    for p in Cs:
        for q in Cs:
            if p == q:
                continue
            u, v = sorted(p)
            w2, w = sorted(q)
            if u[0] == w2[0] and v[0] == w[0] and u != w2 and v != w:
                if (frozenset((u, w)) in Es) != (frozenset((v, w2)) in Es):
                    return True
    return False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--samples', type=int, default=60)
    ap.add_argument('--seed', type=int, default=101)
    ap.add_argument('--noq6', action='store_true')
    ap.add_argument('--out', required=True)
    ap.add_argument('--time-limit', type=float, default=1200)
    a = ap.parse_args()
    t0 = time.time()
    P = a.P
    rng = random.Random(a.seed)
    clauses, pool, info = M.build(P, 1, coinc=True, card=False, word_selectors=True)
    rclauses, rpool, rinfo = M.build(P, 1, coinc=True, card=False, q6=not a.noq6)
    assert all(rpool.obj2id[k] == pool.obj2id[k] for k in rpool.obj2id if k[0] in ('e', 'c'))
    tags = ('R1', 'R2', 'R3', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5') + (() if a.noq6 else ('Q6',))
    rules = [c for c, t in zip(rclauses, rinfo['tags']) if t in tags]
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
    glist = list(gvar)
    words = [tuple(t) for t in itertools.product(range(3), repeat=P)]
    req = {t: pool.id(('req', t)) for t in words}
    full = Solver(name='cadical195', bootstrap_with=clauses)
    rs = Solver(name='cadical195', bootstrap_with=rules)
    V = M.verts(P)
    st = {'P': P, 'seed': a.seed, 'noq6': a.noq6, 'samples': 0, 'by_mode': {}, 'valid_checks': 0,
          'valid_disagree_cnf_vs_mine': 0, 'excl_checks': 0, 'excl_disagree_cnf_vs_mine': 0,
          'config_vs_mine_disagree': 0, 'multi_checks': 0, 'multi_disagree': 0,
          'excl_true_total': 0, 'excl_via_coincident_anchor': 0, 'excl_by_T3_disjoint_vertexwise': 0,
          'excl_needing_same_setting_credit': 0, 'valid_same_setting_T3': 0, 'max_class_size': 0,
          'samples_with_crossed_pair': 0, 'examples': []}
    modes = ['rand', 'dup', 'chain', 'dense', 'zero']
    while st['samples'] < a.samples and time.time() - t0 < a.time_limit:
        mode = modes[st['samples'] % len(modes)]
        pe = rng.uniform(0.2, 0.6)
        pc = {'rand': 0.15, 'dup': 0.15, 'chain': 0.15, 'dense': 0.5, 'zero': 0.0}[mode]
        rs.set_phases([(v if rng.random() < pe else -v) for v in evar.values()]
                      + [(v if rng.random() < pc else -v) for v in cvar.values()])
        forced = []
        if mode == 'rand':
            forced = [cvar[p] for p in rng.sample(cross, rng.randint(0, 3))]
        elif mode == 'dup':
            x, y = rng.sample(range(P), 2)
            pi = rng.sample(range(3), 3)
            forced = [cvar[M.vk((x, i), (y, pi[i]))] for i in range(3)]
            forced += [cvar[p] for p in rng.sample(cross, rng.randint(0, 2))]
        elif mode == 'chain':
            xs = rng.sample(range(P), min(P, rng.choice([3, 4])))
            vs = [(x, rng.randrange(3)) for x in xs]
            forced = [cvar[M.vk(vs[i], vs[i + 1])] for i in range(len(vs) - 1)]
            forced += [cvar[p] for p in rng.sample(cross, rng.randint(0, 2))]
        elif mode == 'dense':
            forced = [cvar[p] for p in rng.sample(cross, rng.randint(2, 6))]
        elif mode == 'zero':
            forced = [-v for v in cvar.values()]
        if not rs.solve(assumptions=forced):
            continue
        model = set(l for l in rs.get_model() if l > 0)
        E = [p for p in cross if evar[p] in model]
        C = [p for p in cross if cvar[p] in model]
        cfg = M.Config(P, E, C)
        my = MySem(P, E, C)
        st['samples'] += 1
        st['by_mode'][mode] = st['by_mode'].get(mode, 0) + 1
        st['max_class_size'] = max(st['max_class_size'], max(len(m) for m in cfg.members.values()))
        # crossed pair: two classes sharing the same two settings
        cl2 = [frozenset(v[0] for v in m) for m in cfg.members.values() if len(m) >= 2]
        if any(len(s1 & s2) >= 2 for s1, s2 in itertools.combinations(cl2, 2)):
            st['samples_with_crossed_pair'] += 1
        fixed = [evar[p] if evar[p] in model else -evar[p] for p in cross]
        fixed += [cvar[p] if cvar[p] in model else -cvar[p] for p in cross]
        valid_groups = []
        for g in glist:
            assum = fixed + [gvar[h] if h == g else -gvar[h] for h in glist]
            cnf_valid = full.solve(assumptions=assum)
            mv = my.valid(g)
            cv = cfg.group_valid(list(g))
            st['valid_checks'] += 1
            if cv != mv:
                st['config_vs_mine_disagree'] += 1
            if cnf_valid != mv:
                st['valid_disagree_cnf_vs_mine'] += 1
                st['valid_cnf_only' if cnf_valid else 'valid_sem_only'] = st.get('valid_cnf_only' if cnf_valid else 'valid_sem_only', 0) + 1
                if len(st['examples']) < 10:
                    st['examples'].append({'kind': 'valid', 'E': E, 'C': C, 'g': g, 'cnf': cnf_valid, 'sem': mv})
            if not (cnf_valid or mv):
                continue
            if mv:
                valid_groups.append(g)
                if len(g) == 3 and len({v[0] for v in g}) < 3:
                    st['valid_same_setting_T3'] += 1
            for t in words:
                word = [(x, t[x]) for x in range(P)]
                ce = full.solve(assumptions=assum + [req[t]])
                me = my.excluded(word, g) and mv
                ke = cfg.excluded(word, list(g)) and cv
                st['excl_checks'] += 1
                if ke != me:
                    st['config_vs_mine_disagree'] += 1
                if ce != me:
                    st['excl_disagree_cnf_vs_mine'] += 1
                    kk = 'excl_cnf_only' if ce else 'excl_sem_only'
                    st[kk] = st.get(kk, 0) + 1
                    try:
                        q6v = q6_violated(E, C)
                    except Exception:
                        q6v = None
                    st['disagree_samples_q6_violated'] = st.get('disagree_samples_q6_violated', 0) + (1 if q6v else 0)
                    if len(st['examples']) < 10:
                        st['examples'].append({'kind': 'excl', 'E': E, 'C': C, 'g': g, 'word': t, 'cnf': ce, 'sem': me})
                if me:
                    st['excl_true_total'] += 1
                    ws = set(word)
                    if not (ws & set(g)):
                        if any(cfg.cls[n] == cfg.cls[q] for n in word for q in g):
                            st['excl_via_coincident_anchor'] += 1
                        elif len(g) == 3:
                            st['excl_by_T3_disjoint_vertexwise'] += 1
                    # needs a same-setting credited orthogonality: some outcome's only zeros are same-setting
                    for q in g:
                        zs = [n for n in word if cfg.recorded(q, n)]
                        if zs and all(n[0] == q[0] for n in zs):
                            st['excl_needing_same_setting_credit'] += 1
                            break
        # multi-group sets
        for _ in range(3):
            if len(valid_groups) < 2:
                break
            S = rng.sample(valid_groups, min(len(valid_groups), rng.randint(2, 4)))
            assum = fixed + [gvar[h] if h in S else -gvar[h] for h in glist]
            for t in rng.sample(words, min(20, len(words))):
                word = [(x, t[x]) for x in range(P)]
                ce = full.solve(assumptions=assum + [req[t]])
                me = any(my.excluded(word, g) for g in S)
                st['multi_checks'] += 1
                if ce != me:
                    st['multi_disagree'] += 1
                    if len(st['examples']) < 10:
                        st['examples'].append({'kind': 'multi', 'E': E, 'C': C, 'S': S, 'word': t, 'cnf': ce, 'sem': me})
        if st['samples'] % 5 == 0:
            st['elapsed_s'] = round(time.time() - t0, 1)
            json.dump(st, open(a.out, 'w'), default=str, indent=1)
            print(json.dumps({k: v for k, v in st.items() if k != 'examples'}), flush=True)
    st['elapsed_s'] = round(time.time() - t0, 1)
    st['stopped_by_time_limit'] = st['samples'] < a.samples
    json.dump(st, open(a.out, 'w'), default=str, indent=1)
    print('FINAL', json.dumps({k: v for k, v in st.items() if k != 'examples'}), flush=True)
    if st['examples']:
        print('EXAMPLE', json.dumps(st['examples'][0], default=str)[:3000])


if __name__ == '__main__':
    main()
