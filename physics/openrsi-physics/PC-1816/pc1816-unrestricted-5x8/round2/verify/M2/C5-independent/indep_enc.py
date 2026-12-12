#!/usr/bin/env python3
"""Independent re-check (verifier C5) of the coverage encoding of track M2's coincident-ray CNF.

Only cmodel.build is imported from the track (it is the object under test).  Everything else is
written here from the model definition in the track's docstring / results.json:
  * my own class-level semantics (classes = closure of C, recorded orthogonality between classes,
    credited zeros per Bob outcome, group validity);
  * configurations from two independent sources:
      geo  -- exactly realizable configurations: integer diagonal K (often degenerate), integer or
              Gaussian-integer K-orthogonal triples as settings (duplicates / shared rays / permuted
              copies allowed), e = exact Hermitian orthogonality, c = exact proportionality;
      sat  -- random models of the rule clauses (R1'..Q5 + Q6) with my own phase / forcing scheme;
  * test per configuration, EXHAUSTIVE over single Bob groups and all words (coverage by a group
    set is a union of single-group coverages in both the semantics and the CNF, the latter checked
    separately on random multi-group sets):
      validity : CNF (no word required) SAT with exactly this group on  <=>  group semantically valid;
      complete : CNF SAT with all semantically excluded words required;
      sound    : no semantically non-excluded word can be required (one SAT call with an
                 activation clause OR req(t); a hit is resolved word by word).
  * geo configurations must also satisfy every base rule clause of the CNF (rule validity spot check).
usage: indep_enc.py --P 4 --geo 150 --sat 150 --multi 3 --seed 101 --out FILE
"""
import argparse
import itertools
import json
import os
import random
import sys
import time

TRACK = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
sys.path.insert(0, TRACK)
import cmodel as M  # noqa: E402  (object under test: M.build only)
from pysat.solvers import Solver  # noqa: E402


# ------------------------------------------------------------------ my semantics (from the definition)
def verts(P):
    return [(x, i) for x in range(P) for i in range(3)]


class Sem:
    def __init__(self, P, E, C):
        self.P = P
        V = verts(P)
        adj = {v: set() for v in V}
        for a, b in C:
            adj[a].add(b)
            adj[b].add(a)
        self.cls = {}
        for v in V:
            if v in self.cls:
                continue
            comp, st = set(), [v]
            while st:
                w = st.pop()
                if w not in comp:
                    comp.add(w)
                    st.extend(adj[w])
            rep = min(comp)
            for w in comp:
                self.cls[w] = rep
        self.rec = set()
        self.E = set()
        for a, b in E:
            self.E.add(frozenset((a, b)))
            if a[0] != b[0]:
                self.rec.add((self.cls[a], self.cls[b]))
                self.rec.add((self.cls[b], self.cls[a]))

    def r(self, a, n):
        return (self.cls[a], self.cls[n]) in self.rec

    def valid(self, g):
        if len(g) == 1:
            return True
        if len(g) == 2:
            u, v = g
            return u[0] != v[0] and frozenset((u, v)) in self.E
        return all(self.r(a, b) for a, b in itertools.combinations(g, 2))

    def outcomes(self, g):
        outs = [('ray', a) for a in g]
        if len(g) == 1:
            outs += [('perp', (g[0],)), ('perp', (g[0],))]
        elif len(g) == 2:
            outs += [('perp', tuple(g))]
        return outs

    MUT = None

    def zero(self, out, n):
        kind, d = out
        if kind == 'ray':
            if Sem.MUT == 'ray_vertex_level':      # negative control: only direct e-edges credited
                return frozenset((d, n)) in self.E
            return self.r(d, n)
        if Sem.MUT == 'perp_exact':                # negative control: perp credited only at the anchor itself
            return any(n == a for a in d)
        return any(self.cls[n] == self.cls[a] for a in d)

    def excluded(self, word, g):
        return all(any(self.zero(o, n) for n in word) for o in self.outcomes(g))


# ------------------------------------------------------------------ exact geometric configurations
def canon(v):
    """canonical representative of the ray of an integer / Gaussian-integer vector (tuple of complex)."""
    for z in v:
        if z != 0:
            break
    # multiply by a unit so that the first nonzero entry has re > 0, im >= 0
    for u in (1, 1j, -1, -1j):
        w = z * u
        if w.real > 0 and w.imag >= 0:
            return tuple(complex(t * u) for t in v)
    raise AssertionError


def herm(u, v, K=(1, 1, 1)):
    return sum(complex(a).conjugate() * k * b for a, b, k in zip(u, v, K))


def prop(u, v):
    return all(u[i] * v[j] - u[j] * v[i] == 0 for i in range(3) for j in range(3))


def ray_pool(kind):
    if kind == 'real2':
        S = [0, 1, -1, 2, -2]
    elif kind == 'real1':
        S = [0, 1, -1]
    elif kind == 'gauss':
        S = [0, 1, -1, 1j, -1j]
    else:
        S = [0, 1, -1, 1j, -1j, 1 + 1j, 1 - 1j]
    rays = set()
    for v in itertools.product(S, repeat=3):
        if any(t != 0 for t in v):
            v = tuple(complex(t) for t in v)
            rep = canon(v)
            # reduce real integer vectors by gcd so proportional reps coincide
            rays.add(rep)
    # remove proportional duplicates
    out = []
    for r in sorted(rays, key=lambda t: [(z.real, z.imag) for z in t]):
        if not any(prop(r, s) for s in out):
            out.append(r)
    return out


GEO_CACHE = {}


def triples_for(K, kind):
    key = (K, kind)
    if key not in GEO_CACHE:
        R = ray_pool(kind)
        n = len(R)
        orth = [[herm(R[i], R[j], K) == 0 for j in range(n)] for i in range(n)]
        T = [t for t in itertools.combinations(range(n), 3)
             if orth[t[0]][t[1]] and orth[t[0]][t[2]] and orth[t[1]][t[2]]]
        GEO_CACHE[key] = (R, T)
    return GEO_CACHE[key]


KS = [(1, 1, 1), (1, 1, 2), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 1, 3), (2, 3, 6), (1, 2, 5), (1, 4, 4)]
KINDS = ['real1', 'real2', 'gauss', 'gauss2']


def gen_geo(P, rng):
    while True:
        K = rng.choice(KS)
        kind = rng.choice(KINDS)
        R, T = triples_for(K, kind)
        if len(T) >= 2:
            break
    chosen = []
    for x in range(P):
        if chosen and rng.random() < 0.15:          # duplicated setting (permuted copy)
            t = list(rng.choice(chosen))
        elif chosen and rng.random() < 0.6:          # share a ray or be orthogonal to a used ray
            used = [r for t in chosen for r in t]
            cand = [t for t in T if any(r in used for r in t) or
                    any(herm(R[r], R[s]) == 0 for r in t for s in used)]
            t = list(rng.choice(cand if cand else T))
        else:
            t = list(rng.choice(T))
        rng.shuffle(t)
        chosen.append(tuple(t))
    vec = {(x, i): R[chosen[x][i]] for x in range(P) for i in range(3)}
    V = verts(P)
    E, C = [], []
    for u, v in itertools.combinations(V, 2):
        if u[0] == v[0]:
            continue
        if herm(vec[u], vec[v]) == 0:
            E.append((u, v))
        if prop(vec[u], vec[v]):
            C.append((u, v))
    return E, C, {'K': K, 'kind': kind, 'settings': [[str(R[r]) for r in t] for t in chosen]}


# ------------------------------------------------------------------ CNF harness
class Harness:
    def __init__(self, P, cnf_mut=None):
        self.P = P
        clauses, pool, info = M.build(P, 1, coinc=True, card=False)
        self.pool = pool
        tags = info['tags']
        if cnf_mut == 'no_served_propagation':    # negative control: drop the zz witnesses
            clauses = [[l for l in cl if not (l > 0 and pool.id2obj.get(l, ('?',))[0] == 'zz')]
                       if (cl and cl[0] < 0 and pool.id2obj.get(-cl[0], ('?',))[0] == 'srv') else cl
                       for cl in clauses]
        if cnf_mut == 'no_tri_extra':             # negative control: drop the dw (T3-disjoint) route
            clauses = [[l for l in cl if pool.id2obj.get(l, ('?',))[0] != 'dw'] if (cl and all(x > 0 for x in cl)) else cl
                       for cl in clauses]
        if cnf_mut == 'no_induced_s':             # negative control: s(q,n) has no witnesses
            clauses = [[cl[0]] if (cl and cl[0] < 0 and pool.id2obj.get(-cl[0], ('?',))[0] == 's') else cl
                       for cl in clauses]
        self.cross = info['cross']
        self.ev = {p: pool.obj2id[('e',) + p] for p in self.cross}
        self.cv = {p: pool.obj2id[('c',) + p] for p in self.cross}
        self.gv = {}
        for u, g in info['g1'].items():
            self.gv[(u,)] = g
        for k, g in info['g2'].items():
            self.gv[tuple(k)] = g
        for k, g in info['g3'].items():
            self.gv[tuple(k)] = g
        # word clauses: identified here from variable names (all-positive clauses over cw/dw vars)
        top = pool.top
        self.req = {}
        new = []
        self.base_rule = []
        nword = 0
        for cl, tg in zip(clauses, tags):
            names = [pool.id2obj.get(abs(l)) for l in cl]
            if all(l > 0 for l in cl) and all(nm is not None and nm[0] in ('cw', 'dw') for nm in names):
                ts = {nm[1] for nm in names}
                assert len(ts) == 1, 'word clause mixing words'
                t = ts.pop()
                assert t not in self.req, 'two word clauses for one word'
                top += 1
                self.req[t] = top
                new.append(cl + [-top])
                nword += 1
            else:
                new.append(cl)
                if all(pool.id2obj.get(abs(l), ('?',))[0] in ('e', 'c') for l in cl):
                    self.base_rule.append(cl)
        self.words = [tuple(t) for t in itertools.product(range(3), repeat=P)]
        assert nword == len(self.words) and set(self.req) == set(self.words)
        self.top = top
        self.clauses = new
        self.reset()

    def reset(self):
        self.s = Solver(name='cadical195', bootstrap_with=self.clauses)
        self.act = self.top + 1000

    def fixed(self, E, C):
        Es = {M.vk(*p) for p in E}
        Cs = {M.vk(*p) for p in C}
        return ([v if p in Es else -v for p, v in self.ev.items()] +
                [v if p in Cs else -v for p, v in self.cv.items()])

    def rules_ok(self, E, C):
        """exact evaluation of the base rule clauses (e/c-only clauses) on (E, C)."""
        a = set(self.fixed(E, C))
        bad = [cl for cl in self.base_rule if not any(l in a for l in cl)]
        return bad

    def gonly(self, gs):
        gs = set(gs)
        return [v if k in gs else -v for k, v in self.gv.items()]

    def any_covered(self, ass, words):
        """SAT with at least one of `words` required?"""
        if not words:
            return False
        self.act += 1
        a = self.act
        self.s.add_clause([-a] + [self.req[t] for t in words])
        r = self.s.solve(assumptions=ass + [a])
        self.s.add_clause([-a])
        return r


def test_config(H, sem, E, C, rng, multi, stats, tag):
    P = H.P
    fx = H.fixed(E, C)
    words = H.words
    wl = {t: [(x, t[x]) for x in range(P)] for t in words}
    base_sat = H.s.solve(assumptions=fx + H.gonly([]))
    if not base_sat:
        stats['base_unsat'] += 1
        stats['examples'].append({'kind': 'base_unsat', 'src': tag, 'E': E, 'C': C})
        return
    valid = []
    for g in H.gv:
        ga = H.gonly([g])
        vc = H.s.solve(assumptions=fx + ga)
        vs = sem.valid(g)
        stats['validity_checks'] += 1
        if vc != vs:
            stats['validity_mismatch'] += 1
            if len(stats['examples']) < 10:
                stats['examples'].append({'kind': 'validity', 'src': tag, 'g': g, 'cnf': vc, 'sem': vs, 'E': E, 'C': C})
            continue
        if not vs:
            continue
        valid.append(g)
        key = 'valid_T%d' % len(g) + ('same' if len(g) == 3 and len({v[0] for v in g}) < 3 else '')
        stats[key] = stats.get(key, 0) + 1
        ex = [t for t in words if sem.excluded(wl[t], g)]
        nex = [t for t in words if t not in set(ex)]
        if len(g) == 3:
            gcl = {sem.cls[a] for a in g}
            for t in ex:
                if not any(sem.cls[n] in gcl for n in wl[t]):
                    stats['dw_route_exclusions'] = stats.get('dw_route_exclusions', 0) + 1
                    # some anchor whose only recorded partners in the word lie in its own setting
                    if any(all(n[0] == q[0] for n in wl[t] if sem.r(q, n)) for q in g):
                        stats['dw_route_needing_same_setting'] = stats.get('dw_route_needing_same_setting', 0) + 1
        stats['group_tests'] += 1
        stats['words_excluded'] += len(ex)
        if len(g) == 3 and len({v[0] for v in g}) < 3:
            stats['same_setting_T3_groups'] += 1
        if any(sem.cls[v] != v or any(sem.cls[w] == v and w != v for w in sem.cls) for v in g):
            stats['groups_on_merged_class'] += 1
        rc = H.s.solve(assumptions=fx + ga + [H.req[t] for t in ex])
        if not rc:
            stats['complete_fail'] += 1
            if len(stats['examples']) < 10:
                stats['examples'].append({'kind': 'complete', 'src': tag, 'g': g, 'E': E, 'C': C})
        else:
            stats['complete_ok'] += 1
        if H.any_covered(fx + ga, nex):
            bad = [t for t in nex if H.s.solve(assumptions=fx + ga + [H.req[t]])]
            stats['sound_fail'] += 1
            if len(stats['examples']) < 10:
                stats['examples'].append({'kind': 'sound', 'src': tag, 'g': g, 'words': bad[:5], 'E': E, 'C': C})
        else:
            stats['sound_ok'] += 1
    # random multi-group sets (union property)
    for _ in range(multi):
        if len(valid) < 2:
            break
        gs = rng.sample(valid, min(len(valid), rng.randint(2, 5)))
        ga = H.gonly(gs)
        ex = [t for t in words if any(sem.excluded(wl[t], g) for g in gs)]
        nex = [t for t in words if t not in set(ex)]
        ok1 = H.s.solve(assumptions=fx + ga + [H.req[t] for t in ex])
        ok2 = not H.any_covered(fx + ga, nex)
        stats['multi_tests'] += 1
        if ok1 and ok2:
            stats['multi_ok'] += 1
        else:
            stats['multi_fail'] += 1
            if len(stats['examples']) < 10:
                stats['examples'].append({'kind': 'multi', 'src': tag, 'gs': gs, 'complete': ok1, 'sound': ok2, 'E': E, 'C': C})


def gen_sat(H, rule_solver, rule_ev, rule_cv, rng):
    P = H.P
    cross = H.cross
    pe = rng.choice([0.25, 0.4, 0.55])
    pc = rng.choice([0.1, 0.25, 0.4])
    rule_solver.set_phases([(v if rng.random() < pe else -v) for v in rule_ev.values()] +
                           [(v if rng.random() < pc else -v) for v in rule_cv.values()])
    # force a few coincidences, sometimes a whole duplicated setting, sometimes a 3-class
    forced = []
    mode = rng.random()
    if mode < 0.2:
        x, y = rng.sample(range(P), 2)
        pi = list(range(3)); rng.shuffle(pi)
        forced = [M.vk((x, i), (y, pi[i])) for i in range(3)]
    elif mode < 0.4 and P >= 3:
        x, y, z = rng.sample(range(P), 3)
        i, j, k = rng.randrange(3), rng.randrange(3), rng.randrange(3)
        forced = [M.vk((x, i), (y, j)), M.vk((y, j), (z, k))]
    else:
        forced = rng.sample(cross, rng.randint(0, 3))
    if not rule_solver.solve(assumptions=[rule_cv[p] for p in forced]):
        return None
    m = set(l for l in rule_solver.get_model() if l > 0)
    E = [p for p in cross if rule_ev[p] in m]
    C = [p for p in cross if rule_cv[p] in m]
    return E, C


def gen_tri(H, rule_solver, rule_ev, rule_cv, rng):
    """force: a triple T (anchors may share a setting), pairwise recorded-orthogonal, and a word w
    avoiding T in which every anchor has a recorded partner (possibly in its own setting, through a
    coincidence).  Returns a rules(+Q6)-consistent (E, C) or None."""
    P = H.P
    V = verts(P)
    T = rng.sample(V, 3)
    t = [rng.randrange(3) for _ in range(P)]
    w = [(x, t[x]) for x in range(P)]
    if set(T) & set(w):
        return None
    ass = []

    def rel(q, n):
        if q[0] != n[0]:
            ass.append(rule_ev[M.vk(q, n)])
        else:
            r = rng.choice([v for v in V if v[0] != q[0]])
            ass.append(rule_cv[M.vk(q, r)])
            ass.append(rule_ev[M.vk(r, n)])
    for a, b in itertools.combinations(T, 2):
        rel(a, b)
    for q in T:
        n = rng.choice(w)
        if rng.random() < 0.4:
            n = w[q[0]]                     # partner in the anchor's own setting (needs a coincidence)
        rel(q, n)
    pe = rng.choice([0.1, 0.25, 0.4])
    pc = rng.choice([0.05, 0.15, 0.3])
    rule_solver.set_phases([(v if rng.random() < pe else -v) for v in rule_ev.values()] +
                           [(v if rng.random() < pc else -v) for v in rule_cv.values()])
    if not rule_solver.solve(assumptions=ass):
        return None
    m = set(l for l in rule_solver.get_model() if l > 0)
    E = [p for p in H.cross if rule_ev[p] in m]
    C = [p for p in H.cross if rule_cv[p] in m]
    return E, C


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--geo', type=int, default=100)
    ap.add_argument('--sat', type=int, default=100)
    ap.add_argument('--tri', type=int, default=0)
    ap.add_argument('--multi', type=int, default=3)
    ap.add_argument('--seed', type=int, default=101)
    ap.add_argument('--out', default=None)
    ap.add_argument('--time', type=float, default=1e9)
    ap.add_argument('--sem-mut', default=None)
    ap.add_argument('--cnf-mut', default=None)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    t0 = time.time()
    Sem.MUT = a.sem_mut
    H = Harness(a.P, a.cnf_mut)
    stats = {k: 0 for k in ['configs_geo', 'configs_sat', 'geo_with_coincidence', 'sat_with_coincidence',
                            'geo_rule_violations', 'base_unsat', 'validity_checks', 'validity_mismatch',
                            'group_tests', 'words_excluded', 'complete_ok', 'complete_fail', 'sound_ok',
                            'sound_fail', 'multi_tests', 'multi_ok', 'multi_fail', 'same_setting_T3_groups',
                            'groups_on_merged_class', 'geo_edges_total', 'geo_coinc_total', 'geo_classes_ge3']}
    stats['examples'] = []
    stats['geo_rule_violation_examples'] = []
    # rule clauses incl. Q6 for the sat source
    rcl, rpool, rinfo = M.build(a.P, 1, coinc=True, card=False, q6=True)
    rules = [c for c, t in zip(rcl, rinfo['tags']) if t in ('R1', 'R2', 'R3', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5', 'Q6')]
    q6only = [c for c, t in zip(rcl, rinfo['tags']) if t == 'Q6']
    rs = Solver(name='cadical195', bootstrap_with=rules)
    rev = {p: rpool.obj2id[('e',) + p] for p in H.cross}
    rcv = {p: rpool.obj2id[('c',) + p] for p in H.cross}
    n = 0
    stats['configs_tri'] = 0
    stats['tri_attempts'] = 0
    while (stats['configs_geo'] < a.geo or stats['configs_sat'] < a.sat or stats['configs_tri'] < a.tri) \
            and time.time() - t0 < a.time:
        use_tri = stats['configs_tri'] < a.tri and rng.random() < 0.5
        use_geo = (not use_tri) and stats['configs_geo'] < a.geo and (stats['configs_sat'] >= a.sat or rng.random() < 0.5)
        if not use_tri and not use_geo and stats['configs_sat'] >= a.sat:
            use_tri = stats['configs_tri'] < a.tri
            use_geo = not use_tri
        if use_tri:
            stats['tri_attempts'] += 1
            r = gen_tri(H, rs, rev, rcv, rng)
            if r is None:
                continue
            E, C = r
            stats['configs_tri'] += 1
            tag = 'tri'
        elif use_geo:
            E, C, meta = gen_geo(a.P, rng)
            bad = H.rules_ok(E, C)
            # Q6 check on geo configurations too (exact)
            ass = {}
            for p in H.cross:
                ass[rev[p]] = p in {M.vk(*q) for q in E}
                ass[rcv[p]] = p in {M.vk(*q) for q in C}
            bad6 = [cl for cl in q6only if not any((l > 0) == ass.get(abs(l), None) for l in cl)]
            if bad or bad6:
                stats['geo_rule_violations'] += 1
                if len(stats['geo_rule_violation_examples']) < 5:
                    stats['geo_rule_violation_examples'].append({'meta': meta, 'E': E, 'C': C,
                                                                 'n_bad': len(bad), 'n_bad_q6': len(bad6)})
                continue
            stats['configs_geo'] += 1
            stats['geo_edges_total'] += len(E)
            stats['geo_coinc_total'] += len(C)
            tag = 'geo'
            if C:
                stats['geo_with_coincidence'] += 1
        else:
            r = gen_sat(H, rs, rev, rcv, rng)
            if r is None:
                continue
            E, C = r
            stats['configs_sat'] += 1
            tag = 'sat'
            if C:
                stats['sat_with_coincidence'] += 1
        sem = Sem(a.P, E, C)
        sizes = {}
        for v, rep in sem.cls.items():
            sizes[rep] = sizes.get(rep, 0) + 1
        if any(s >= 3 for s in sizes.values()):
            stats['geo_classes_ge3' if tag == 'geo' else 'sat_classes_ge3'] = \
                stats.get('geo_classes_ge3' if tag == 'geo' else 'sat_classes_ge3', 0) + 1
        test_config(H, sem, E, C, rng, a.multi, stats, tag)
        n += 1
        if n % 25 == 0:
            H.reset()
            print(json.dumps({k: v for k, v in stats.items() if not k.endswith('examples')}), flush=True)
    stats['seconds'] = round(time.time() - t0, 1)
    stats['sem_mut'] = a.sem_mut
    stats['cnf_mut'] = a.cnf_mut
    stats['P'] = a.P
    stats['seed'] = a.seed
    print(json.dumps({k: v for k, v in stats.items() if not k.endswith('examples')}), flush=True)
    if stats['examples']:
        print('EXAMPLE', json.dumps(stats['examples'][0], default=str)[:3000])
    if a.out:
        json.dump(stats, open(a.out, 'w'), default=str, indent=1)


if __name__ == '__main__':
    main()
