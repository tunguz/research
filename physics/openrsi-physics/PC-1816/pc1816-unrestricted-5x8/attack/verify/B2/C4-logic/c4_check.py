#!/usr/bin/env python3
"""Adversarial check of claim C4 (track B2, 4x11 steered-basis model, PC-1816).

C4: cores {0,1,3,5,6,7,8,9,10,12,13,14,15,17,18,19,20,21,23,24} of state_fresh.json already make
the (graph_sat base + symbreak lex) formula UNSAT; dropping any single one makes it SAT; the 20 cores
have 176 edges and 192,564 image clauses; the 20-core CNF has 210,071 clauses.

What this script does (independently of core_usage.py):
  1. regenerates base + lex with the archived graph_sat / symbreak (same call as core_usage.py);
  2. recomputes every core's relabelling orbit with its OWN code (full group S_4 x S_3^4 acting on
     all edges -- not cegar.images) and counts edges / images;
  3. parses proof/P4B11_B2_minimal.cnf.gz and compares it clause-by-clause with base + lex (in order)
     and with the union of the 20 orbits (as a set of literal sets), reporting extra / missing clauses;
  4. irredundancy: for each of the 20 cores, solves base + lex + the other 19 orbits with a solver
     different from CaDiCaL (minisat22, cross-checked with glucose4 on request) and checks the
     returned model against EVERY clause in pure Python; also records that the model falsifies at
     least one image clause of the removed core;
  5. re-solves the full 20-core formula with glucose4 and minisat22 (UNSAT expected);
  6. writes a weakened CNF (20-core formula minus core 0's orbit) for the drup_check negative control.

usage: c4_check.py [--skip-solve]
"""
import argparse
import gzip
import itertools
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
B2 = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'exact', 'cegar4x11'))
NONMAX = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'nonmax'))
sys.path.insert(0, NONMAX)

SUBSET = [0, 1, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24]


def my_orbit(edges, P):
    """Orbit of an edge set under (permutations of settings) x (outcome permutations per setting)."""
    out = set()
    perms3 = list(itertools.permutations(range(3)))
    for pi in itertools.permutations(range(P)):
        for sig in itertools.product(perms3, repeat=P):
            img = []
            for (x, i), (y, j) in edges:
                a = (pi[x], sig[x][i])
                b = (pi[y], sig[y][j])
                img.append((a, b) if a < b else (b, a))
            out.add(frozenset(img))
    return out


def read_cnf(path):
    clauses = []
    hdr = None
    with gzip.open(path, 'rt') as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith('c'):
                continue
            if line.startswith('p'):
                hdr = line.split()
                continue
            lits = list(map(int, line.split()))
            assert lits[-1] == 0, 'clause not terminated on its line'
            clauses.append(lits[:-1])
    return hdr, clauses


def check_model(model, clauses):
    ms = set(model)
    bad = 0
    for c in clauses:
        if not any(l in ms for l in c):
            bad += 1
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--skip-solve', action='store_true')
    ap.add_argument('--out', default=os.path.join(HERE, 'c4_check.json'))
    a = ap.parse_args()
    import graph_sat as GS
    import symbreak
    from pysat.solvers import Solver

    res = {}
    st = json.load(open(os.path.join(B2, 'state_fresh.json')))
    P, B = st['P'], st['B']
    assert (P, B) == (4, 11)
    cores = [[(tuple(u), tuple(v)) for u, v in C] for C in st['cores']]
    res['n_cores_in_state'] = len(cores)

    # 1. base + lex (same call as core_usage.py)
    cnf, ids, V, cross = GS.build(P, B, None, True, False)
    base = [list(c) for c in cnf.clauses]

    def ev(u, v):
        if u > v:
            u, v = v, u
        return ids.id(('e', u, v))

    lex = symbreak.clauses(P, ev, ids)
    res['base_clauses'] = len(base)
    res['lex_clauses'] = len(lex)
    nv_bl = max(abs(l) for c in base + lex for l in c)
    res['max_var_base_lex'] = nv_bl

    # 2. own orbits
    t0 = time.time()
    orbits = {k: my_orbit(cores[k], P) for k in range(len(cores))}
    res['orbit_seconds'] = round(time.time() - t0, 1)
    res['orbit_sizes'] = {k: len(orbits[k]) for k in range(len(cores))}
    res['edges_per_core'] = {k: len(set(cores[k])) for k in range(len(cores))}
    res['subset_total_edges'] = sum(len(set(cores[k])) for k in SUBSET)
    res['subset_total_images'] = sum(len(orbits[k]) for k in SUBSET)
    res['all25_total_images'] = sum(len(orbits[k]) for k in range(len(cores)))
    # overlaps between orbits (would make 'image clauses' counts ambiguous)
    allimgs = {}
    overlap = 0
    for k in SUBSET:
        for img in orbits[k]:
            if img in allimgs:
                overlap += 1
            allimgs.setdefault(img, k)
    res['subset_orbit_overlaps'] = overlap
    res['settings_per_core'] = {k: len({w[0] for e in cores[k] for w in e}) for k in range(len(cores))}

    def img_clause(img):
        return [-ev(u, v) for u, v in sorted(img)]

    # 3. compare with the archived minimal CNF
    hdr, cl = read_cnf(os.path.join(B2, 'proof', 'P4B11_B2_minimal.cnf.gz'))
    res['cnf_header'] = hdr
    res['cnf_clauses_read'] = len(cl)
    nbl = len(base) + len(lex)
    res['cnf_prefix_equals_base_plus_lex_in_order'] = (cl[:nbl] == base + lex)
    rest = cl[nbl:]
    res['cnf_rest'] = len(rest)
    rest_sets = [frozenset(c) for c in rest]
    res['cnf_rest_duplicates'] = len(rest_sets) - len(set(rest_sets))
    want = {frozenset(img_clause(img)) for img in allimgs}
    got = set(rest_sets)
    res['cnf_rest_minus_orbits'] = len(got - want)
    res['orbits_minus_cnf_rest'] = len(want - got)
    res['cnf_rest_equals_union_of_20_orbits'] = (got == want)
    # every rest clause is all-negative over edge variables only
    evar_ids = {ev(u, v) for u, v in cross}
    res['rest_clauses_all_negative_edge_literals'] = all(all(l < 0 and -l in evar_ids for l in c) for c in rest)
    # sanity: dropped cores (2,4,11,16,22) are not present
    dropped = [k for k in range(len(cores)) if k not in SUBSET]
    res['dropped_cores'] = dropped
    res['dropped_core_orbit_clauses_present'] = {k: sum(1 for img in orbits[k] if frozenset(img_clause(img)) in got)
                                                 for k in dropped}

    # 6. weakened CNF for the drup_check negative control: minus core 0's orbit
    c0 = {frozenset(img_clause(img)) for img in orbits[0]}
    weak = [c for c in cl if not (len(c) and frozenset(c) in c0 and all(l < 0 for l in c))]
    # careful: only drop clauses from the image part
    weak = cl[:nbl] + [c for c in rest if frozenset(c) not in c0]
    res['weak_cnf_clauses'] = len(weak)
    wpath = os.path.join(HERE, 'minimal_minus_core0.cnf.gz')
    with gzip.open(wpath, 'wt') as f:
        f.write(f'p cnf {hdr[2]} {len(weak)}\n')
        for c in weak:
            f.write(' '.join(map(str, c)) + ' 0\n')

    if not a.skip_solve:
        # 5. full 20-core formula with non-CaDiCaL solvers
        full = cl
        res['full_resolve'] = {}
        for name in ('glucose4', 'minisat22'):
            t1 = time.time()
            with Solver(name=name, bootstrap_with=full) as s:
                ok = s.solve()
                r = {'result': 'UNSAT' if ok is False else 'SAT', 'seconds': round(time.time() - t1, 1)}
                if ok:
                    r['model_violations'] = check_model(s.get_model(), full)
            res['full_resolve'][name] = r
            print(name, r, flush=True)
        # 4. irredundancy
        irr = {}
        for k in SUBSET:
            ok_k = {frozenset(img_clause(img)) for img in orbits[k]}
            f_k = cl[:nbl] + [c for c in rest if frozenset(c) not in ok_k]
            t1 = time.time()
            with Solver(name='minisat22', bootstrap_with=f_k) as s:
                ok = s.solve()
                m = s.get_model() if ok else None
            r = {'clauses': len(f_k), 'removed': len(cl) - len(f_k), 'result': 'SAT' if ok else 'UNSAT',
                 'seconds': round(time.time() - t1, 2)}
            if ok:
                r['model_violations_of_reduced_formula'] = check_model(m, f_k)
                ms = set(m)
                r['falsified_images_of_removed_core'] = sum(1 for c in ok_k if not any(l in ms for l in c))
                # decode the edges of the model for the record
                r['model_edges'] = sorted([[list(u), list(v)] for u, v in cross if ev(u, v) in ms])
                r['model_edge_count'] = len(r['model_edges'])
                # which other (dropped) cores' images it falsifies (should be possible: dropped cores are
                # redundant only in presence of the others)
            irr[k] = r
            print(k, {kk: vv for kk, vv in r.items() if kk != 'model_edges'}, flush=True)
        res['irredundancy'] = irr
        res['irredundant_all_SAT_and_models_valid'] = all(
            irr[k]['result'] == 'SAT' and irr[k]['model_violations_of_reduced_formula'] == 0
            and irr[k]['falsified_images_of_removed_core'] >= 1 for k in SUBSET)
    json.dump(res, open(a.out, 'w'), indent=1, default=str)
    print(json.dumps({k: v for k, v in res.items() if k not in ('irredundancy', 'orbit_sizes', 'edges_per_core',
                                                                'settings_per_core')}, default=str), flush=True)


if __name__ == '__main__':
    main()
