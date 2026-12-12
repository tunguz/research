#!/usr/bin/env python3
"""C4 independent audit (run2).

1. Recompute the relabelling orbits of the track's cores with my own code
   (group S_3 wr S_4: permute the 4 settings and the 3 outcomes inside each
   setting) and my own clause encoding (one clause  OR_{edges} -e(u,v)  per
   distinct image edge set).
2. Rebuild the base model clauses from the archived model definition
   (nonmax/graph_sat.build with the served-vertex clause off, plus
   nonmax/symbreak lex-leader clauses) -- these define "the formula" and are
   used as model definition only.
3. Compare base + lex + union(orbits of the 20 listed cores) with the track's
   P4B11_B2_minimal.cnf (as clause sets and as line counts).
4. Irredundance: for every listed core k, solve base + lex + union of the
   other 19 orbits with a solver different from the track's cadical195 and
   verify the returned model clause-by-clause in Python (exact SAT witness).
5. Write my regenerated 20-core CNF for an independent proof run.
"""
import itertools
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', '..'))   # pc1816-unrestricted-5x8
sys.path.insert(0, os.path.join(ROOT, 'nonmax'))
import graph_sat  # noqa: E402  (model definition)
import symbreak   # noqa: E402  (model definition)
from pysat.solvers import Solver  # noqa: E402

STATE = os.path.join(ROOT, 'attack', 'exact', 'cegar4x11', 'state_fresh.json')
SCR = '/private/tmp/claude-501/s/047177606681/scratchpad/c4run2'
TRACK_CNF = os.path.join(SCR, 'minimal.cnf')
SUB = [0, 1, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24]
SOLVER = sys.argv[1] if len(sys.argv) > 1 else 'lingeling'


def read_dimacs(fn):
    hdr = None
    cls = []
    cur = []
    with open(fn) as f:
        for line in f:
            if line.startswith('c'):
                continue
            if line.startswith('p'):
                t = line.split()
                hdr = (int(t[2]), int(t[3]))
                continue
            for tok in line.split():
                v = int(tok)
                if v == 0:
                    cls.append(tuple(sorted(cur)))
                    cur = []
                else:
                    cur.append(v)
    assert not cur
    return hdr, cls


def my_orbit(core):
    """All distinct images of an edge list under S_3 wr S_4."""
    E = [(tuple(a), tuple(b)) for a, b in core]
    p3 = list(itertools.permutations(range(3)))
    p4 = list(itertools.permutations(range(4)))
    imgs = set()
    n = 0
    for s in p4:
        for pis in itertools.product(p3, repeat=4):
            n += 1
            img = []
            for (x, i), (y, j) in E:
                u = (s[x], pis[x][i])
                v = (s[y], pis[y][j])
                if u > v:
                    u, v = v, u
                img.append((u, v))
            imgs.add(frozenset(img))
    assert n == 31104
    return imgs


def main():
    t0 = time.time()
    out = {'solver_for_irredundance': SOLVER}
    state = json.load(open(STATE))
    cores = state['cores']
    assert len(cores) == 25
    out['n_edges_sub'] = sum(len(cores[k]) for k in SUB)
    out['core_sizes_sub'] = {k: len(cores[k]) for k in SUB}
    out['core0'] = cores[0]

    # model definition
    cnf, pool, V, cross = graph_sat.build(P=4, B=11, E=None, tri_extra=True, symbreak=False)
    base = [tuple(sorted(c)) for c in cnf.clauses]

    def ev(u, v):
        if u > v:
            u, v = v, u
        return pool.id(('e', u, v))
    nb = pool.top
    lex = [tuple(sorted(c)) for c in symbreak.clauses(4, ev, pool)]
    out['vars_after_base'] = nb
    out['vars_after_lex'] = pool.top
    out['n_base'] = len(base)
    out['n_lex'] = len(lex)
    # sanity: edge variables are exactly the 54 cross pairs
    evars = {ev(u, v) for u, v in cross}
    out['n_edge_vars'] = len(evars)

    # my orbits
    orbit_cls = {}
    for k in range(25):
        imgs = my_orbit(cores[k])
        orbit_cls[k] = {tuple(sorted(-ev(u, v) for (u, v) in img)) for img in imgs}
        # each image must keep the edge count (no edge collapses)
        assert all(len(c) == len(cores[k]) for c in orbit_cls[k])
    out['orbit_sizes'] = {k: len(orbit_cls[k]) for k in range(25)}
    out['sum_orbit_sizes_sub'] = sum(len(orbit_cls[k]) for k in SUB)
    union_sub = set().union(*[orbit_cls[k] for k in SUB])
    out['union_orbit_sub'] = len(union_sub)
    out['sum_orbit_sizes_all25'] = sum(len(orbit_cls[k]) for k in range(25))
    # pairwise overlaps / subsumption among images of different cores
    overlaps = []
    for a, b in itertools.combinations(range(25), 2):
        ov = len(orbit_cls[a] & orbit_cls[b])
        if ov:
            overlaps.append([a, b, ov])
    out['orbit_overlaps_any_pair'] = overlaps
    print('orbits done', round(time.time() - t0, 1), 's', flush=True)

    # compare with the track's minimal CNF
    hdr, track = read_dimacs(TRACK_CNF)
    out['track_header'] = hdr
    out['track_lines'] = len(track)
    track_set = set(track)
    out['track_distinct'] = len(track_set)
    mine = set(base) | set(lex) | union_sub
    out['mine_distinct'] = len(mine)
    out['mine_lines_if_concatenated'] = len(base) + len(lex) + len(union_sub)
    out['set_equal'] = (mine == track_set)
    out['track_minus_mine'] = [list(c) for c in list(track_set - mine)[:10]]
    out['mine_minus_track'] = [list(c) for c in list(mine - track_set)[:10]]
    out['n_track_minus_mine'] = len(track_set - mine)
    out['n_mine_minus_track'] = len(mine - track_set)
    # which part of the CNF consists of image clauses
    img_in_track = track_set - set(base) - set(lex)
    out['track_image_part'] = len(img_in_track)
    out['track_image_part_equals_union_sub'] = (img_in_track == union_sub)
    # no images of the 5 dropped cores beyond those shared with listed cores
    dropped = [k for k in range(25) if k not in SUB]
    out['dropped_cores'] = dropped
    out['dropped_orbit_clauses_present'] = {k: len((orbit_cls[k] - union_sub) & track_set) for k in dropped}
    # line-order structure of the track file
    nB, nL = len(base), len(lex)
    out['track_prefix_is_base'] = (track[:nB] == base)
    out['track_next_is_lex'] = (track[nB:nB + nL] == lex)
    print(json.dumps({k: out[k] for k in ('set_equal', 'track_lines', 'mine_lines_if_concatenated', 'n_base', 'n_lex', 'sum_orbit_sizes_sub', 'union_orbit_sub', 'n_edges_sub')}), flush=True)

    # write my regenerated formula (my own clause order: base, lex, orbits sorted)
    allcls = base + lex + sorted(union_sub)
    with open(os.path.join(SCR, 'regen20.cnf'), 'w') as f:
        f.write(f'p cnf {pool.top} {len(allcls)}\n')
        for c in allcls:
            f.write(' '.join(map(str, c)) + ' 0\n')

    # irredundance with model verification
    irr = {}
    witnesses = {}
    for k in SUB:
        t1 = time.time()
        rest = set().union(*[orbit_cls[j] for j in SUB if j != k])
        formula = base + lex + sorted(rest)
        with Solver(name=SOLVER, bootstrap_with=formula) as s:
            ok = s.solve()
            model = s.get_model() if ok else None
        rec = {'sat': bool(ok), 'clauses': len(formula), 'seconds': round(time.time() - t1, 2)}
        if ok:
            ms = set(model)
            bad = sum(1 for c in formula if not any(l in ms for l in c))
            rec['model_violations'] = bad
            # the dropped core must be violated somewhere (else the 20-core formula would be SAT)
            only_k = orbit_cls[k] - rest
            rec['violated_clauses_of_dropped_orbit'] = sum(1 for c in only_k if not any(l in ms for l in c))
            edges = sorted([u, v] for u, v in cross if ev(u, v) in ms)
            witnesses[k] = edges
            rec['n_edges'] = len(edges)
        irr[k] = rec
        print(k, rec, flush=True)
    out['irredundance'] = irr
    out['irredundant'] = all(r['sat'] and r['model_violations'] == 0 for r in irr.values())
    out['witness_edges'] = witnesses

    # full 20-core regenerated formula: solve with SOLVER (verdict only)
    t1 = time.time()
    with Solver(name=SOLVER, bootstrap_with=allcls) as s:
        ok = s.solve()
    out['full20_solver_verdict'] = 'SAT' if ok else 'UNSAT'
    out['full20_seconds'] = round(time.time() - t1, 2)
    out['elapsed'] = round(time.time() - t0, 1)
    json.dump(out, open(os.path.join(HERE, f'audit_c4_{SOLVER}.json'), 'w'), indent=1, default=list)
    print('full20', out['full20_solver_verdict'], 'irredundant', out['irredundant'], 'elapsed', out['elapsed'], flush=True)


if __name__ == '__main__':
    main()
