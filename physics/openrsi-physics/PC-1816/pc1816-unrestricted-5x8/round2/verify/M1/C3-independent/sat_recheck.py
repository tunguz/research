#!/usr/bin/env python3
"""Independent re-check (verifier C3) of: "with the 29 certified cores plus the 141 provisional blocks,
the 5x8 formula is still SAT".

The formula under test is re-generated from the archived encoders (graph_sat.build rules 1-3 + cover with
B=8, symbreak lex-leader, closure_enc with the state's parameters L=3, PM=2, PJ=2, distinct=True).
Core blocking is done by MY OWN lazy loop: solve with a different SAT solver (glucose4, not cadical195),
decode the edge graph, search with my own backtracking embedder for relabelled images (injective setting
map + outcome permutation per setting) of ALL 170 cores of the state (29 exact + 170 provisional, the
29 superseded provisional ones coincide with exact ones), block every image found, re-solve.
A model whose graph contains no image of any core satisfies the formula with ALL images blocked.
The final model is then checked independently: every clause of the formula, rules 1-3, the number of Bob
groups, and the cover of all 3^5 Alice words recomputed from the T1/T2/T3 exclusion rules.
"""
import itertools
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
TRACK = os.path.join(ROOT, 'round2', 'steered', 'exact5x8')
OUT = os.path.join(ROOT, 'round2', 'verify', 'M1', 'C3-independent')
sys.path.insert(0, os.path.join(ROOT, 'nonmax'))
sys.path.insert(0, TRACK)
T0 = time.time()


def log(m):
    print(f'[{time.time() - T0:7.1f}s] {m}', flush=True)


def canon(u, v):
    u, v = tuple(u), tuple(v)
    return (u, v) if u < v else (v, u)


def core_edges(lst):
    return sorted({canon(u, v) for u, v in lst})


def images_in_graph(cedges, gset, P=5, cap=200):
    """All images of the core edge set inside graph edge set gset (set of canon pairs)."""
    parts = sorted({w[0] for e in cedges for w in e})
    # order parts greedily by number of core edges to already ordered parts
    order = []
    rest = list(parts)
    while rest:
        best = max(rest, key=lambda p: (sum(1 for u, v in cedges if (u[0] == p and v[0] in order) or
                                            (v[0] == p and u[0] in order)),
                                        sum(1 for u, v in cedges if p in (u[0], v[0]))))
        order.append(best)
        rest.remove(best)
    perms = list(itertools.permutations(range(3)))
    out = set()
    sig, pis = {}, {}

    def ok_with(p):
        for u, v in cedges:
            if u[0] == p and v[0] in sig or v[0] == p and u[0] in sig:
                a = (sig[u[0]], pis[u[0]][u[1]])
                b = (sig[v[0]], pis[v[0]][v[1]])
                if canon(a, b) not in gset:
                    return False
        return True

    def rec(k):
        if len(out) >= cap:
            return
        if k == len(order):
            img = frozenset(canon((sig[u[0]], pis[u[0]][u[1]]), (sig[v[0]], pis[v[0]][v[1]])) for u, v in cedges)
            out.add(img)
            return
        p = order[k]
        used = set(sig.values())
        for t in range(P):
            if t in used:
                continue
            sig[p] = t
            for pi in perms:
                pis[p] = pi
                if ok_with(p):
                    rec(k + 1)
                del pis[p]
            del sig[p]

    rec(0)
    return [sorted(i) for i in out]


def check_rules(edges, P):
    V = [(x, i) for x in range(P) for i in range(3)]
    E = set(edges)
    adj = {u: set() for u in V}
    for u, v in edges:
        assert u[0] != v[0], 'same-setting edge'
        adj[u].add(v)
        adj[v].add(u)
    bad = []
    # at most 2 neighbours in another part
    for u in V:
        for x in range(P):
            if x != u[0] and sum(1 for w in adj[u] if w[0] == x) > 2:
                bad.append(('deg3', u, x))
    # C4-free (cycle u-v-w-z-u with 4 distinct vertices, consecutive in different settings)
    for u in V:
        for v in adj[u]:
            for w in adj[v]:
                if w == u:
                    continue
                for z in adj[w]:
                    if z in (u, v):
                        continue
                    if u in adj[z]:
                        bad.append(('C4', u, v, w, z))
    # no hexagon between two parts: exactly a permutation pattern of non-edges
    for x, y in itertools.combinations(range(P), 2):
        for perm in itertools.permutations(range(3)):
            if all(canon((x, i), (y, j)) in E for i in range(3) for j in range(3) if j != perm[i]):
                bad.append(('hex', x, y, perm))
    return bad


def cover_check(edges, groups, P):
    """Recompute exclusion of all 3^P words: T1/T2/T3 groups serve their vertices; a word is excluded if
    it contains a served vertex u and a neighbour of u; T3 extra: a triangle group T disjoint from the word
    in which every q in T has a neighbour in the word (in a setting different from q's)."""
    adj = {}
    for u, v in edges:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    served = set()
    tri = []
    for g in groups:
        g = [tuple(w) for w in g]
        if len(g) == 2:
            assert canon(*g) in set(edges), 'T2 group without its edge'
        if len(g) == 3:
            assert all(canon(a, b) in set(edges) for a, b in itertools.combinations(g, 2)), 'T3 not triangle'
            assert len({w[0] for w in g}) == 3
            tri.append(g)
        served |= set(g)
    uncovered = []
    for t in itertools.product(range(3), repeat=P):
        word = [(x, t[x]) for x in range(P)]
        ws = set(word)
        exc = any(u in served and any(w in adj.get(u, ()) for w in word if w != u) for u in word)
        if not exc:
            for T in tri:
                if ws & set(T):
                    continue
                if all(any(w in adj.get(q, ()) for w in word if w[0] != q[0]) for q in T):
                    exc = True
                    break
        if not exc:
            uncovered.append(t)
    return uncovered


def main():
    from pysat.solvers import Solver
    import graph_sat as GS
    import symbreak
    import closure_enc as CE
    solver_name = sys.argv[1] if len(sys.argv) > 1 else 'glucose4'
    tlimit = float(sys.argv[2]) if len(sys.argv) > 2 else 1500.0
    st = json.load(open(os.path.join(TRACK, 'state_5x8_final.json')))
    P, B = 5, 8
    assert st['P'] == 5 and st['closure'] == {'L': 3, 'PM': 2, 'PJ': 2, 'distinct': True}
    cnf, ids, V, cross = GS.build(P, B, None, True, False)

    def ev(u, v):
        u, v = canon(u, v)
        return ids.id(('e', u, v))

    clauses = [list(c) for c in cnf.clauses]
    nbase = len(clauses)
    clauses += symbreak.clauses(P, ev, ids)
    nlex = len(clauses) - nbase
    enc = CE.Enc(P, ev, ids, 3, 2, 2, distinct=True)
    ncl = 0
    for name, cl in enc.clauses().items():
        clauses += cl
        ncl += len(cl)
    log(f'formula: base {nbase} lex {nlex} closure {ncl} total {len(clauses)} vars {ids.top}')
    cores = []
    for k, C in enumerate(st['cores']):
        cores.append(('exact', k, core_edges(C)))
    for k, pr in enumerate(st['provisional']):
        cores.append(('prov', k, core_edges(pr['blocked'])))
    log(f'cores to block: {len(cores)} (exact {len(st["cores"])}, provisional {len(st["provisional"])}, '
        f'of which superseded {sum(1 for p in st["provisional"] if p.get("superseded_by_exact") is not None)})')
    evar = {canon(u, v): ev(u, v) for u, v in cross}
    s = Solver(name=solver_name, bootstrap_with=clauses)
    added = []
    it = 0
    result = None
    hits_by_core = {}
    while True:
        if time.time() - T0 > tlimit:
            result = 'time limit'
            break
        it += 1
        t1 = time.time()
        ok = s.solve()
        dt = time.time() - t1
        if not ok:
            result = 'UNSAT'
            log(f'iter {it}: UNSAT ({dt:.1f}s)')
            break
        model = s.get_model()
        ms = set(l for l in model if l > 0)
        gedges = sorted(e for e, var in evar.items() if var in ms)
        gset = set(gedges)
        newcl = []
        for kind, k, ce in cores:
            for img in images_in_graph(ce, gset, P):
                newcl.append([-evar[e] for e in img])
                hits_by_core[f'{kind}{k}'] = hits_by_core.get(f'{kind}{k}', 0) + 1
        log(f'iter {it}: SAT ({dt:.1f}s), {len(gedges)} edges, {len(newcl)} core images found')
        if not newcl:
            result = 'SAT'
            break
        for c in newcl:
            s.add_clause(c)
        added += newcl
    rec = {'solver': solver_name, 'iterations': it, 'result': result, 'blocking_clauses_added': len(added),
           'formula_clauses': len(clauses), 'vars': ids.top, 'seconds': round(time.time() - T0, 1),
           'hits_by_core': hits_by_core}
    if result == 'SAT':
        # independent checks of the final model
        full = {abs(l): (l > 0) for l in model}
        viol = sum(1 for c in clauses if not any(full.get(abs(l), False) == (l > 0) for l in c))
        viol_add = sum(1 for c in added if not any(full.get(abs(l), False) == (l > 0) for l in c))
        groups = []
        for obj, var in ids.obj2id.items():
            if isinstance(obj, tuple) and obj and obj[0] in ('g1', 'g2', 'g3') and var in ms:
                groups.append([list(w) for w in obj[1:]])
        bad = check_rules(gedges, P)
        unc = cover_check(gedges, groups, P)
        # re-run the embedding check on the final model against every core (no cap)
        leftover = sum(len(images_in_graph(ce, gset, P, cap=10 ** 6)) for _, _, ce in cores)
        rec.update({'final_model': {'edges': [[list(u), list(v)] for u, v in gedges], 'groups': groups,
                                    'n_groups': len(groups), 'clauses_violated': viol,
                                    'added_blocks_violated': viol_add, 'rule_violations': len(bad),
                                    'uncovered_words': len(unc), 'core_images_in_final_graph': leftover}})
        log(f'final model: groups {len(groups)}, clause violations {viol}, rule violations {len(bad)}, '
            f'uncovered words {len(unc)}, core images {leftover}')
    json.dump(rec, open(os.path.join(OUT, f'sat_recheck_{solver_name}.json'), 'w'), indent=1)
    log(f'done: {result}')


if __name__ == '__main__':
    main()
