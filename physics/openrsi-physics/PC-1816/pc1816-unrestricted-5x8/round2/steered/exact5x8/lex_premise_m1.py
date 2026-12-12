#!/usr/bin/env python3
"""Check of the lex-leader premises for a track-M1 CNF (written by final_check.py).

Reads NAME.cnf.gz / NAME.varmap.json.gz / NAME.sections.json and the loop state, and checks with
its own group action (vertex permutations preserving settings, acting on every variable kind):
 1. the 3P-3+(P-1) generators of nonmax/symbreak.py generate the full relabelling group
    (order P! * 6^P), by breadth-first closure on the 3P vertices;
 2. INVARIANCE: the clause set  base(non-counter) + closure + full-orbit blocks  is mapped onto
    itself by every generator (semantic variables only; the counter is checked separately);
 3. LAZY: every clause in the lazy section is the image of a certified core under an explicit
    relabelling (setting map injective, outcome maps permutations), i.e. it belongs to the full
    orbit of a certified core; hence  CNF  is a subset of  F_full + lex + counter  where F_full
    (base + closure + all images of all certified cores) is invariant;
 4. the remaining clauses are exactly symbreak.clauses (lex) and the at-most-B sequential counter of
    graph_sat over exactly the Bob-group variables (regenerated and compared clause by clause;
    plus SAT/UNSAT on random B / B+1 subsets);
 5. lex_leq encodes <=_lex exactly (brute force, permuted shared variables).
Consequence (lex-leader): CNF UNSAT => F_full + counter UNSAT => no realizable configuration of the
model (every realizable one gives a model of F_full + counter with the semantic assignment).

usage: lex_premise_m1.py NAME STATE_JSON
"""
import gzip
import itertools
import json
import os
import random
import sys

import m1util as U


def vt(x):
    return tuple(vt(y) for y in x) if isinstance(x, list) else x


def main():
    name, state_path = sys.argv[1], sys.argv[2]
    coinc = '--model' in sys.argv and sys.argv[sys.argv.index('--model') + 1] == 'coincident'
    import graph_sat as GS
    import symbreak
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    from pysat.solvers import Solver
    st = json.load(open(state_path))
    P, B = st['P'], st['B']
    st.setdefault('cores', [])
    st.setdefault('lazy_images', [])
    st.setdefault('full_max', 3)
    sections = json.load(open(name + '.sections.json'))
    vm = {int(k): vt(v) for k, v in json.load(gzip.open(name + '.varmap.json.gz', 'rt')).items()}
    obj2id = {o: i for i, o in vm.items()}
    clauses = []
    with gzip.open(name + '.cnf.gz', 'rt') as f:
        cur = []
        for line in f:
            if line[0] in 'cp':
                continue
            for t in line.split():
                x = int(t)
                if x == 0:
                    clauses.append(tuple(cur))
                    cur = []
                else:
                    cur.append(x)
    print('clauses read', len(clauses), 'sections', [(s, n) for s, n in sections if n], flush=True)
    sec = {}
    pos = 0
    for s, n in sections:
        sec[s] = clauses[pos:pos + n]
        pos += n
    assert pos == len(clauses)

    SEM = {'e', 'g1', 'g2', 'g3', 's', 'c', 'd', 'R', 'P', 'E', 'I', 'H', 'sc', 'z'}

    def is_sem(v):
        o = vm.get(v)
        return o is not None and o[0] in SEM

    base_sem = [c for c in sec['base'] if all(is_sem(abs(l)) for l in c)]
    counter = [c for c in sec['base'] if not all(is_sem(abs(l)) for l in c)]
    closure = [c for s, cl in sec.items() if s.startswith('closure:') or s.startswith('coinc:') for c in cl]
    full = sec['full']
    lazy = sec['lazy']
    pfull = sec.get('prov_full', [])
    plazy = sec.get('prov_lazy', [])
    prov_idx = None
    info_path = name + '.json'
    if os.path.exists(info_path):
        prov_idx = json.load(open(info_path)).get('provisional_premises')
    lex = sec.get('lex', [])
    print(f'base semantic {len(base_sem)}, counter {len(counter)}, closure {len(closure)}, full {len(full)}, '
          f'lazy {len(lazy)}, lex {len(lex)}', flush=True)

    # ---- group action
    def act(pi, rho):
        vx = lambda w: (pi[w[0]], rho[w[0]][w[1]])

        def word(t):
            out = [None] * P
            for x in range(P):
                out[pi[x]] = rho[x][t[x]]
            return tuple(out)

        def srt(a, b):
            return (a, b) if a < b else (b, a)

        def obj(o):
            k = o[0]
            if k == 'e':
                return ('e',) + srt(vx(o[1]), vx(o[2]))
            if k == 'g1':
                return ('g1', vx(o[1]))
            if k == 'g2':
                return ('g2',) + srt(vx(o[1]), vx(o[2]))
            if k == 'g3':
                return ('g3',) + tuple(sorted(vx(w) for w in o[1:]))
            if k == 's':
                return ('s', vx(o[1]))
            if k == 'sc':
                return ('sc', vx(o[1]))
            if k == 'z':
                return ('z', vx(o[1]), vx(o[2]))
            if k == 'c':
                return ('c', word(o[1]), vx(o[2]))
            if k == 'd':
                return ('d', word(o[1]), tuple(sorted(vx(w) for w in o[2])))
            if k == 'R':
                a, b = vx(o[1]), vx(o[2])
                a, b = srt(a, b)
                return ('R', a, b, o[3])
            if k == 'P':
                a, b, kk = vx(o[1]), vx(o[2]), o[3]
                if a > b:
                    a, b, kk = b, a, -kk
                return ('P', a, b, kk)
            if k == 'E':
                return ('E', vx(o[1]))
            if k == 'I':
                return ('I',) + srt(vx(o[1]), vx(o[2]))
            if k == 'H':
                # H(a,m,b,c,j) with b < c; swapping b, c turns it into H(a, m+j, c', b', -j)
                a, m, b, c, j = vx(o[1]), o[2], vx(o[3]), vx(o[4]), o[5]
                if b < c:
                    return ('H', a, m, b, c, j)
                return ('H', a, m + j, c, b, -j)
            raise ValueError(o)

        def lit(l):
            j = obj2id[obj(vm[abs(l)])]
            return j if l > 0 else -j
        return lit

    gens = []
    idp = list(range(P))
    idr = [[0, 1, 2] for _ in range(P)]
    for x in range(P):
        for i in range(2):
            r = [row[:] for row in idr]
            r[x][i], r[x][i + 1] = i + 1, i
            gens.append((idp, r))
    for x in range(P - 1):
        p = idp[:]
        p[x], p[x + 1] = x + 1, x
        gens.append((p, idr))

    # 1. group order (permutations of the 3P vertices encoded as integers)
    nV = 3 * P
    verts = [(x, i) for x in range(P) for i in range(3)]
    vidx = {w: k for k, w in enumerate(verts)}
    gp = [tuple(vidx[(g[0][w[0]], g[1][w[0]][w[1]])] for w in verts) for g in gens]

    def enc(t):
        v = 0
        for k, x in enumerate(t):
            v |= x << (4 * k)
        return v

    def dec(v):
        return [(v >> (4 * k)) & 15 for k in range(nV)]

    start = enc(tuple(range(nV)))
    seen = {start}
    frontier = [start]
    while frontier:
        nxt = []
        for hv in frontier:
            h = dec(hv)
            for g in gp:
                cv = enc(tuple(g[h[k]] for k in range(nV)))
                if cv not in seen:
                    seen.add(cv)
                    nxt.append(cv)
        frontier = nxt
    from math import factorial
    order_ok = len(seen) == factorial(P) * 6 ** P
    print('1. group order generated:', len(seen), '(expect', factorial(P) * 6 ** P, ')', order_ok, flush=True)
    del seen

    # 2. invariance of base_sem + closure + full
    Sset = {frozenset(c) for c in base_sem + closure + full + pfull}
    inv_all = True
    for k, g in enumerate(gens):
        lit = act(*g)
        img = {frozenset(lit(l) for l in c) for c in Sset}
        inv = img == Sset
        inv_all &= inv
        print(f'2. generator {k}: invariant {inv}', flush=True)
    print('2. ALL GENERATORS PRESERVE base(semantic) + closure + full-orbit blocks:', inv_all, '| distinct clauses',
          len(Sset), flush=True)

    # 3. lazy clauses are images of certified cores
    cores = [U.edges_from_json(C) for C in st['cores']]
    lz_ok = len(st['lazy_images']) == len(lazy)
    bad = 0
    for li, cl in zip(st['lazy_images'], lazy):
        rl = li['relabel']
        sig = {int(k): v for k, v in rl['settings'].items()}
        pis = {int(k): v for k, v in rl['outcomes'].items()}
        core = cores[li['core']]
        parts = sorted({w[0] for e in core for w in e})
        okmap = (sorted(sig) == parts and len(set(sig.values())) == len(parts)
                 and all(0 <= v < P for v in sig.values())
                 and all(sorted(pis[x]) == [0, 1, 2] for x in parts))
        img = U.canon_edges([((sig[u[0]], pis[u[0]][u[1]]), (sig[v[0]], pis[v[0]][v[1]])) for u, v in core])
        want = frozenset(-obj2id[('e',) + e] for e in img)
        if not okmap or frozenset(cl) != want:
            bad += 1
    lz_ok &= bad == 0
    print(f'3. lazy clauses that are certified-core images: {len(lazy) - bad}/{len(lazy)}', lz_ok, flush=True)

    # 3p. provisional premises (conditional statement): prov_full = full orbits of the small provisional
    #     cores; prov_lazy = images of the large provisional cores (the core itself or a recorded relabelling)
    prov_ok = True
    if pfull or plazy:
        want_set = set(prov_idx or [])
        provs = [U.edges_from_json(pr['blocked']) for pr in st['provisional']]
        import cegar as CG0
        wantf = set()
        for k, Cb in enumerate(provs):
            if k in want_set and U.nparts(Cb) <= st['full_max']:
                for img in CG0.images(Cb, P):
                    wantf.add(frozenset(-obj2id[('e',) + tuple(sorted(e))] for e in img))
        prov_ok &= wantf == {frozenset(c) for c in pfull}
        allowed = set()
        for k, Cb in enumerate(provs):
            if k in want_set and U.nparts(Cb) > st['full_max']:
                allowed.add(frozenset(-obj2id[('e',) + e] for e in Cb))
        for li in st.get('prov_lazy_images', []):
            if li['prov'] not in want_set:
                continue
            rl = li['relabel']
            sig = {int(k): v for k, v in rl['settings'].items()}
            pis = {int(k): v for k, v in rl['outcomes'].items()}
            core = provs[li['prov']]
            parts = sorted({w[0] for e in core for w in e})
            okmap = (sorted(sig) == parts and len(set(sig.values())) == len(parts)
                     and all(sorted(pis[x]) == [0, 1, 2] for x in parts))
            img = U.canon_edges([((sig[u[0]], pis[u[0]][u[1]]), (sig[v[0]], pis[v[0]][v[1]])) for u, v in core])
            if okmap:
                allowed.add(frozenset(-obj2id[('e',) + e] for e in img))
        nbad = sum(1 for c in plazy if frozenset(c) not in allowed)
        prov_ok &= nbad == 0
        print(f'3p. provisional premises: prov_full orbit-closed {wantf == {frozenset(c) for c in pfull}}; '
              f'prov_lazy clauses that are provisional-core images {len(plazy) - nbad}/{len(plazy)}', prov_ok, flush=True)

    # 3b. full section = union of full orbits of the cores on <= full_max settings
    import cegar as CG
    want_full = set()
    for C in cores:
        if U.nparts(C) <= st['full_max']:
            for img in CG.images(C, P):
                want_full.add(frozenset(-obj2id[('e',) + tuple(sorted(e))] for e in img))
    full_ok = want_full == {frozenset(c) for c in full}
    print('3b. full section == union of full orbits of small cores:', full_ok, len(want_full), flush=True)

    # 4. lex clauses and counter
    if coinc:
        import coincident_model as CM
        cnf, pool, V, cross = CM.build(P, B, None, True)
    else:
        cnf, pool, V, cross = GS.build(P, B, None, True, False)

    def ev(u, v):
        u, v = sorted((u, v))
        return pool.id(('e', u, v))
    lexcl = symbreak.clauses(P, ev, pool)
    # map fresh pool ids to this CNF's ids through the objects
    def remap(c):
        out = []
        for l in c:
            o = pool.id2obj[abs(l)] if hasattr(pool, 'id2obj') else None
            if o is None:
                o = {i: oo for oo, i in pool.obj2id.items()}[abs(l)]
            j = obj2id.get(vt(o) if isinstance(o, list) else o)
            if j is None:
                j = abs(l)      # auxiliary counter variable: ids coincide when regenerated in order
            out.append(j if l > 0 else -j)
        return frozenset(out)
    lex_ok = {frozenset(c) for c in lexcl} == {frozenset(c) for c in lex} and len(lexcl) == len(lex)
    model_secs = sec['base'] + sec.get('coinc:c4', []) + sec.get('coinc:zdef', [])
    base_ok = sorted(map(sorted, cnf.clauses)) == sorted(map(sorted, model_secs))
    print('4. lex section == symbreak.clauses:', lex_ok, len(lex), '| model sections == regenerated',
          'coincident_model.build' if coinc else 'graph_sat.build', 'clauses:', base_ok, flush=True)
    group_vars = sorted(obj2id[o] for o in obj2id if o[0] in ('g1', 'g2', 'g3'))
    cnt_sem = {abs(l) for c in counter for l in c if is_sem(abs(l))}
    if B < len(group_vars):
        print('4. counter semantic vars == group vars:', cnt_sem == set(group_vars), len(group_vars), flush=True)
    rng = random.Random(12345)
    if B >= len(group_vars):
        # vacuous bound: there must be no counter clause at all (any number of Bob settings)
        cnt_ok = len(counter) == 0
        cnt_sem = set(group_vars) if cnt_ok else cnt_sem
        print(f'4. bound B={B} >= number of group variables {len(group_vars)}: counter clauses {len(counter)} '
              f'(must be 0)', cnt_ok, flush=True)
    else:
        res = {B: [], B + 1: []}
        with Solver(name='cadical195', bootstrap_with=counter) as s:
            for k in (B, B + 1):
                for t in range(60):
                    on = set(rng.sample(group_vars, k))
                    res[k].append(s.solve(assumptions=[v if v in on else -v for v in group_vars]))
        cnt_ok = sum(res[B]) == 60 and sum(res[B + 1]) == 0
        print(f'4. counter: {B}-subsets SAT {sum(res[B])}/60; {B + 1}-subsets SAT {sum(res[B + 1])}/60', cnt_ok,
              flush=True)

    # 5. lex_leq brute force
    badl = 0
    tested = 0
    for n in range(1, 8):
        for trial in range(40):
            perm = list(range(n))
            rng.shuffle(perm)
            pl = IDPool()
            xs = [pl.id(('x', k)) for k in range(n)]
            ys = [xs[perm[k]] for k in range(n)]
            cl = symbreak.lex_leq(xs, ys, pl, 'T')
            with Solver(name='minisat22', bootstrap_with=cl) as s:
                for bits in itertools.product([0, 1], repeat=n):
                    asg = [xs[k] if bits[k] else -xs[k] for k in range(n)]
                    yv = tuple(bits[perm[k]] for k in range(n))
                    badl += (tuple(bits) <= yv) != s.solve(assumptions=asg)
                    tested += 1
    print('5. lex_leq brute force: tested', tested, 'mismatches', badl, flush=True)
    allok = order_ok and inv_all and lz_ok and full_ok and prov_ok and lex_ok and base_ok and cnt_ok and badl == 0 \
        and cnt_sem == set(group_vars)
    out = {'group_order_ok': order_ok, 'invariant': inv_all, 'lazy_images_ok': lz_ok, 'full_orbits_ok': full_ok,
           'provisional_premises_ok': prov_ok, 'provisional_premises': prov_idx,
           'lex_ok': lex_ok, 'base_ok': base_ok, 'counter_ok': cnt_ok, 'lexleq_mismatches': badl,
           'clauses': len(clauses), 'semantic_invariant_clauses': len(Sset), 'lazy': len(lazy), 'full': len(full),
           'all_ok': allok}
    print(json.dumps(out))
    print('LEX-LEADER PREMISES HOLD' if allok else 'LEX-LEADER PREMISES FAIL')
    with open(name + '.lexpremise.json', 'w') as f:
        json.dump(out, f, indent=1)


if __name__ == '__main__':
    main()
