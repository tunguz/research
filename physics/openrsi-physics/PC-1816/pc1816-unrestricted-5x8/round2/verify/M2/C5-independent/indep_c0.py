#!/usr/bin/env python3
"""Independent re-check (verifier C5): with every c = 0 the coincident-ray CNF (cmodel.build) agrees
with the archived nonmax/graph_sat.py model.  Two parts:
 (1) exact syntactic check: the e-only rule clauses of cmodel.build(coinc=True) after substituting
     c = 0 equal, as a set of clauses over named edge variables, the e-only clauses of graph_sat.build;
 (2) per sampled edge set E (models of graph_sat's rule clauses with my own random phases, plus E
     from exactly realizable integer configurations with distinct rays), EXHAUSTIVE over single Bob
     groups and all words: group validity and the set of covered words must agree between
       A = graph_sat.build(P, B, tri_extra=True, symbreak=False),
       B = cmodel.build(coinc=False),  C = cmodel.build(coinc=True) with all c = 0,
       S = my own semantics (indep_enc.Sem) with C = {} ;
     plus random multi-group sets.
usage: indep_c0.py --P 4 --samples 300 --seed 9 --out FILE
"""
import argparse
import itertools
import json
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
TRACK = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
NONMAX = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/nonmax'
sys.path.insert(0, HERE)
sys.path.insert(0, TRACK)
sys.path.insert(0, NONMAX)
import cmodel as M  # noqa: E402
import graph_sat as GS  # noqa: E402
from indep_enc import Sem, gen_geo, verts  # noqa: E402
from pysat.solvers import Solver  # noqa: E402


def vk(u, v):
    return (u, v) if u < v else (v, u)


class H:
    """generic harness: named primaries, word clauses identified by name prefix, per-word selectors."""

    def __init__(self, clauses, pool, P, wprefix, groups, cvars=None):
        self.P = P
        self.pool = pool
        cross = [(u, v) for u, v in itertools.combinations(verts(P), 2) if u[0] != v[0]]
        self.cross = cross
        self.ev = {p: pool.obj2id[('e',) + p] for p in cross}
        self.cv = cvars or {}
        self.gv = groups
        top = pool.top
        self.req = {}
        new = []
        for cl in clauses:
            names = [pool.id2obj.get(abs(l)) for l in cl]
            if all(l > 0 for l in cl) and all(nm is not None and nm[0] in wprefix and len(nm) == 3 and isinstance(nm[1], tuple)
                                              for nm in names):
                ts = {nm[1] for nm in names}
                assert len(ts) == 1
                t = ts.pop()
                assert t not in self.req
                top += 1
                self.req[t] = top
                new.append(cl + [-top])
            else:
                new.append(cl)
        self.words = [tuple(t) for t in itertools.product(range(3), repeat=P)]
        assert set(self.req) == set(self.words), (len(self.req), len(self.words))
        self.top = top
        self.clauses = new
        self.s = Solver(name='cadical195', bootstrap_with=new)
        self.act = top + 1000

    def fixed(self, E):
        Es = {vk(*p) for p in E}
        return [v if p in Es else -v for p, v in self.ev.items()] + [-v for v in self.cv.values()]

    def gonly(self, gs):
        gs = set(gs)
        return [v if k in gs else -v for k, v in self.gv.items()]

    def covered(self, ass):
        """set of words coverable under the assumptions (None if the assumptions are UNSAT)."""
        if not self.s.solve(assumptions=ass):
            return None
        out = set()
        rest = list(self.words)
        # find all coverable words: repeatedly ask for 'some remaining word coverable'
        while rest:
            self.act += 1
            a = self.act
            self.s.add_clause([-a] + [self.req[t] for t in rest])
            r = self.s.solve(assumptions=ass + [a])
            m = set(l for l in self.s.get_model() if l > 0) if r else None
            self.s.add_clause([-a])
            if not r:
                break
            hit = [t for t in rest if self.req[t] in m]
            # req true forces the word clause; collect and continue
            out.update(hit)
            rest = [t for t in rest if t not in set(hit)]
        return out


def groups_named(pool, P, kinds_g3_all):
    V = verts(P)
    cross = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    g = {}
    for u in V:
        g[(u,)] = pool.obj2id[('g1', u)]
    for u, v in cross:
        g[(u, v)] = pool.obj2id[('g2', u, v)]
    for T in itertools.combinations(V, 3):
        if ('g3',) + T in pool.obj2id:
            g[T] = pool.obj2id[('g3',) + T]
    return g


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--B', type=int, default=11)
    ap.add_argument('--samples', type=int, default=200)
    ap.add_argument('--seed', type=int, default=9)
    ap.add_argument('--multi', type=int, default=3)
    ap.add_argument('--time', type=float, default=1e9)
    ap.add_argument('--out', default=None)
    ap.add_argument('--neg', action='store_true', help='negative control: graph_sat without tri_extra')
    a = ap.parse_args()
    P, B = a.P, a.B
    rng = random.Random(a.seed)
    t0 = time.time()
    res = {'P': P, 'B': B, 'seed': a.seed, 'negative_control_no_tri_extra': a.neg}
    # ---------------- (1) exact syntactic comparison of the rule clauses
    gcnf, gpool, V, cross = GS.build(P, B, None, not a.neg, False)
    gname = lambda l: ('+' if l > 0 else '-', gpool.id2obj[abs(l)])
    g_rules = set()
    for cl in gcnf.clauses:
        nms = [gpool.id2obj.get(abs(l)) for l in cl]
        if all(nm is not None and nm[0] == 'e' for nm in nms):
            g_rules.add(frozenset(gname(l) for l in cl))
    c1, p1, i1 = M.build(P, 1, coinc=True, card=False)
    c_rules = set()
    other_e_only = 0
    for cl, tg in zip(c1, i1['tags']):
        nms = [p1.id2obj.get(abs(l)) for l in cl]
        if not all(nm is not None and nm[0] in ('e', 'c') for nm in nms):
            continue
        if any(l < 0 and p1.id2obj[abs(l)][0] == 'c' for l in cl):
            continue                      # satisfied by c = 0
        red = [l for l in cl if p1.id2obj[abs(l)][0] == 'e']
        if not red:
            c_rules.add(frozenset())      # would be an empty clause
            continue
        c_rules.add(frozenset(('+' if l > 0 else '-', p1.id2obj[abs(l)]) for l in red))
    res['rules_graph_sat'] = len(g_rules)
    res['rules_cmodel_c0'] = len(c_rules)
    res['rules_equal'] = (g_rules == c_rules)
    res['rules_only_graph_sat'] = len(g_rules - c_rules)
    res['rules_only_cmodel'] = len(c_rules - g_rules)
    print(json.dumps(res), flush=True)
    # ---------------- (2) coverage / validity per single group
    HA = H(gcnf.clauses, gpool, P, ('c', 'd'), groups_named(gpool, P, False))
    c0, p0, i0 = M.build(P, B, coinc=False, card=False)
    HB = H(c0, p0, P, ('cw', 'dw'), groups_named(p0, P, False))
    HC = H(c1, p1, P, ('cw', 'dw'), groups_named(p1, P, True), cvars={p: p1.obj2id[('c',) + p] for p in i1['cross']})
    rule_cls = [cl for cl in gcnf.clauses if all(gpool.id2obj.get(abs(l), ('?',))[0] == 'e' for l in cl)]
    rs = Solver(name='cadical195', bootstrap_with=rule_cls)
    gev = {p: gpool.obj2id[('e',) + p] for p in cross}
    st = {'samples': 0, 'from_geo': 0, 'groups_checked': 0, 'valid_groups': 0, 'validity_disagree': 0,
          'coverage_disagree': 0, 'multi': 0, 'multi_disagree': 0, 'extra_g3_in_C_valid': 0, 'examples': []}
    while st['samples'] < a.samples and time.time() - t0 < a.time:
        if rng.random() < 0.3:
            # exactly realizable configuration with distinct rays (C must be empty)
            E, C, meta = gen_geo(P, rng)
            if C:
                continue
            st['from_geo'] += 1
        else:
            pe = rng.choice([0.3, 0.5, 0.7])
            rs.set_phases([(v if rng.random() < pe else -v) for v in gev.values()])
            forced = []
            for _ in range(rng.choice([0, 1, 2, 3])):          # force triangles (T3 groups)
                xs = rng.sample(range(P), 3)
                tri = [(x, rng.randrange(3)) for x in xs]
                forced += [gev[vk(u, v)] for u, v in itertools.combinations(tri, 2)]
            if not rs.solve(assumptions=forced):
                continue
            m = set(l for l in rs.get_model() if l > 0)
            E = [p for p in cross if gev[p] in m]
        st['samples'] += 1
        sem = Sem(P, E, [])
        fa, fb, fc = HA.fixed(E), HB.fixed(E), HC.fixed(E)
        valid = []
        for g in HC.gv:
            st['groups_checked'] += 1
            covC = HC.covered(fc + HC.gonly([g]))
            vs = sem.valid(g)
            if g in HA.gv:
                covA = HA.covered(fa + HA.gonly([g]))
                covB = HB.covered(fb + HB.gonly([g]))
            else:
                covA = covB = None          # same-setting T3 does not exist in A, B: must be invalid in C
                if covC is not None:
                    st['extra_g3_in_C_valid'] += 1
            covS = ({t for t in HC.words if sem.excluded([(x, t[x]) for x in range(P)], g)} if vs else None)
            vals = [covA is not None, covB is not None, covC is not None, vs]
            if len(set(vals)) != 1:
                st['validity_disagree'] += 1
                if len(st['examples']) < 5:
                    st['examples'].append({'kind': 'validity', 'g': g, 'vals': vals, 'E': E})
                continue
            if not vs:
                continue
            st['valid_groups'] += 1
            st['valid_T%d' % len(g)] = st.get('valid_T%d' % len(g), 0) + 1
            valid.append(g)
            if not (covA == covB == covC == covS):
                st['coverage_disagree'] += 1
                if len(st['examples']) < 5:
                    st['examples'].append({'kind': 'coverage', 'g': g, 'E': E,
                                           'sizes': [len(covA), len(covB), len(covC), len(covS)]})
        for _ in range(a.multi):
            if len(valid) < 2:
                break
            gs = rng.sample(valid, min(len(valid), rng.randint(2, 5)))
            cA = HA.covered(fa + HA.gonly(gs))
            cB = HB.covered(fb + HB.gonly(gs))
            cC = HC.covered(fc + HC.gonly(gs))
            cS = {t for t in HC.words if any(sem.excluded([(x, t[x]) for x in range(P)], g) for g in gs)}
            st['multi'] += 1
            if not (cA == cB == cC == cS):
                st['multi_disagree'] += 1
        if st['samples'] % 20 == 0:
            print(json.dumps({k: v for k, v in st.items() if k != 'examples'}), flush=True)
    res.update(st)
    res['seconds'] = round(time.time() - t0, 1)
    print(json.dumps({k: v for k, v in res.items() if k != 'examples'}), flush=True)
    if a.out:
        json.dump(res, open(a.out, 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
