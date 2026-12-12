#!/usr/bin/env python3
"""C5: independent reconstruction of a replicate's final exact-only CNF and a re-solve with
solvers other than the one that produced the archived DRAT proof (verifier code).

Formula expected = archived model nonmax/graph_sat.build(4, 11, None, tri_extra=True, symbreak=False)
                 + archived nonmax/symbreak.clauses (lex-leader), same variable pool
                 + for every core of the run's state.json: one blocking clause per DISTINCT image of
                   the core under the full relabelling group S_4 (settings) x S_3^4 (outcomes),
                   computed here with this script's own group enumeration.
The archived CNF file is compared with it as a multiset of (sorted) clauses, then the reconstructed
formula is solved with lingeling and glucose3 (python-sat) under a time limit.

usage: c5_cnf_rebuild.py RUN_NAME [--solvers lingeling,glucose3] [--time-limit 600]
"""
import gzip
import itertools
import json
import os
import sys
import threading
import time
from collections import Counter

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
NONMAX = os.path.join(ROOT, 'nonmax')
sys.path.insert(0, NONMAX)
RUNDIR = os.path.join(ROOT, 'attack', 'exact', 'cegar4x11', 'runs')
HERE = os.path.dirname(os.path.abspath(__file__))


def group_maps(P=4):
    maps = []
    for sig in itertools.permutations(range(P)):
        for pis in itertools.product(itertools.permutations(range(3)), repeat=P):
            maps.append({(x, i): (sig[x], pis[x][i]) for x in range(P) for i in range(3)})
    return maps


def main():
    name = sys.argv[1]
    solvers = sys.argv[sys.argv.index('--solvers') + 1].split(',') if '--solvers' in sys.argv else ['lingeling', 'glucose3']
    tl = float(sys.argv[sys.argv.index('--time-limit') + 1]) if '--time-limit' in sys.argv else 600.0
    import graph_sat as GS      # archived model definition (input)
    import symbreak             # archived lex-leader clauses (input)
    from pysat.solvers import Solver
    t0 = time.time()
    st = json.load(open(os.path.join(RUNDIR, name, 'state.json')))
    assert st['P'] == 4 and st['B'] == 11
    cnf, ids, V, cross = GS.build(4, 11, None, True, False)
    nvars_base = ids.top

    def ev(u, v):
        u, v = tuple(u), tuple(v)
        if u > v:
            u, v = v, u
        key = ('e', u, v)
        assert key in ids.obj2id, key       # never create a fresh variable for an edge
        return ids.obj2id[key]

    base = [list(c) for c in cnf.clauses]
    lex = symbreak.clauses(4, ev, ids)
    maps = group_maps(4)
    assert len(maps) == 24 * 6 ** 4
    img_clauses = []
    n_images = []
    for C in st['cores']:
        Ce = [(tuple(u), tuple(v)) for u, v in C]
        imgs = set()
        for m in maps:
            imgs.add(frozenset((min(m[u], m[v]), max(m[u], m[v])) for u, v in Ce))
        n_images.append(len(imgs))
        for img in imgs:
            img_clauses.append([-ev(u, v) for u, v in img])
    mine = base + lex + img_clauses
    # archived CNF
    pname = f'P4B11_{name}'
    arch = []
    hdr = None
    with gzip.open(os.path.join(RUNDIR, name, 'proof', pname + '.cnf.gz'), 'rt') as f:
        for line in f:
            if line.startswith('c'):
                continue
            if line.startswith('p'):
                hdr = line.split()
                continue
            lits = [int(x) for x in line.split()]
            assert lits[-1] == 0
            arch.append(lits[:-1])
    ca = Counter(tuple(sorted(c)) for c in arch)
    cm = Counter(tuple(sorted(c)) for c in mine)
    rec = {'run': name, 'cores': len(st['cores']), 'images_per_core': n_images,
           'image_clauses': len(img_clauses), 'base_clauses': len(base), 'lex_clauses': len(lex),
           'mine_total': len(mine), 'archived_total': len(arch), 'archived_header': hdr,
           'multiset_equal': ca == cm,
           'only_in_archived': sum((ca - cm).values()), 'only_in_mine': sum((cm - ca).values()),
           'max_var_mine': max(abs(l) for c in mine for l in c), 'build_seconds': round(time.time() - t0, 1)}
    print(json.dumps(rec), flush=True)
    rec['solves'] = []
    for sname in solvers:
        t1 = time.time()
        s = Solver(name=sname, bootstrap_with=mine)
        timer = threading.Timer(tl, lambda: s.interrupt())
        timer.start()
        ok = s.solve_limited(expect_interrupt=True)
        timer.cancel()
        r = {'solver': sname, 'result': {True: 'SAT', False: 'UNSAT', None: 'interrupted'}[ok],
             'seconds': round(time.time() - t1, 1)}
        s.delete()
        rec['solves'].append(r)
        print(json.dumps(r), flush=True)
    json.dump(rec, open(os.path.join(HERE, f'cnf_rebuild_{name}.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
