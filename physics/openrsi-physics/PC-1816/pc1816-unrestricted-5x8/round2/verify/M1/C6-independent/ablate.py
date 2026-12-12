#!/usr/bin/env python3
"""Independent ablation (verification of claim C6): P=4, no cardinality bound (every B).

Formula = independent base + closure (gen.py) with one schema group removed
          [+ the track's lex blocks, imported BY NAME from the proved CNF P4Ball_M1 (input data only);
           their soundness premises were verified by lexcheck.py, and invariance of the ablated
           formula under each lex permutation is re-checked here].
usage: ablate.py GROUP SOLVER TIMEOUT OUTJSON [--nolex] [--proof FILE.drat] [--cnf FILE.cnf]
GROUP in perp (hdef+perp+ind), pole, trans, chain (chain+chaineig), eigen (eigR+eigP), none.
SAT models are re-checked against every clause of the solved formula, and the clauses of the removed
schemas that the model violates (for every completion of variables absent from the ablated formula) are counted.
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import gzip
import json
import sys
import threading
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen
import lexcheck as LC
from pysat.solvers import Solver

TRACK = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/exact5x8/proof/P4Ball_M1'
GROUPS = {'perp': ('hdef', 'perp', 'ind'), 'pole': ('pole',), 'trans': ('trans',),
          'chain': ('chain', 'chaineig'), 'eigen': ('eigR', 'eigP'), 'none': ()}


def main():
    grp, sname, tmo, out = sys.argv[1], sys.argv[2], float(sys.argv[3]), sys.argv[4]
    nolex = '--nolex' in sys.argv
    proof = sys.argv[sys.argv.index('--proof') + 1] if '--proof' in sys.argv else None
    cnfout = sys.argv[sys.argv.index('--cnf') + 1] if '--cnf' in sys.argv else None
    P = 4
    Bv = int(sys.argv[sys.argv.index('--B') + 1]) if '--B' in sys.argv else None
    drop = GROUPS[grp]
    keep = tuple(x for x in gen.ALL_CLOSURE if x not in drop)
    pool, sec = gen.build(P, Bv, closure=keep)
    clauses = [c for k in sec for c in sec[k]]
    res = {'P': P, 'B': 'all' if Bv is None else Bv, 'removed': grp, 'removed_schemas': list(drop), 'solver': sname, 'lex': not nolex}
    # invariance of the ablated semantic formula under the lex permutations
    lexinfo = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'runs', 'lexcheck_P4Ball_M1.json')))
    S = set(frozenset((l > 0, pool.names[abs(l) - 1]) for l in c) for k in sec if k != 'card' for c in sec[k])
    inv = []
    for b in lexinfo['blocks']:
        f = LC.vmap(b['sigma_settings'], [tuple(p) for p in b['sigma_outcomes']])
        inv.append(all(frozenset((sg, LC.map_name(n, f, P)) for sg, n in c) in S for c in S))
    res['ablated_formula_invariant_under_lex_perms'] = all(inv)
    if not nolex:
        vm = json.load(gzip.open(TRACK + '.varmap.json.gz', 'rt'))
        name = {int(k): LC.tup(v) for k, v in vm.items()}
        nlex = 0
        with gzip.open(TRACK + '.cnf.gz', 'rt') as f:
            for line in f:
                if line[0] in 'cp':
                    continue
                lits = [int(t) for t in line.split()[:-1]]
                nm = [name[abs(l)] for l in lits]
                if not any(isinstance(n[0], tuple) for n in nm):
                    continue
                c = []
                for l, n in zip(lits, nm):
                    key = ('lexaux',) + n if isinstance(n[0], tuple) else n
                    assert key[0] in ('lexaux', 'e')
                    v = pool.v(key)
                    c.append(v if l > 0 else -v)
                clauses.append(c)
                nlex += 1
        res['lex_clauses_imported'] = nlex
    res['vars'] = len(pool.names)
    res['clauses'] = len(clauses)
    if cnfout:
        with open(cnfout, 'w') as f:
            f.write(f'p cnf {len(pool.names)} {len(clauses)}\n')
            for c in clauses:
                f.write(' '.join(map(str, c)) + ' 0\n')
        res['cnf_file'] = cnfout
    kw = {'with_proof': True} if proof else {}
    with Solver(name=sname, bootstrap_with=clauses, **kw) as Sv:
        timer = threading.Timer(tmo, Sv.interrupt)
        timer.start()
        t1 = time.time()
        r = Sv.solve_limited(expect_interrupt=True)
        timer.cancel()
        res['solve_s'] = round(time.time() - t1, 1)
        res['result'] = {True: 'SAT', False: 'UNSAT', None: 'TIMEOUT'}[r]
        if r is True:
            ms = set(l for l in Sv.get_model() if l > 0)
            val = lambda l: (l in ms) if l > 0 else (-l not in ms)
            res['model_violations_of_solved_formula'] = sum(1 for c in clauses if not any(val(l) for l in c))
            pool2, sec2 = gen.build(P, None)
            viol = {}
            for k in drop:
                nv = 0
                for c in sec2.get(k, []):
                    sat = False
                    for l in c:
                        n = pool2.names[abs(l) - 1]
                        if n not in pool.m:
                            sat = True      # variable absent from the ablated formula: free
                            break
                        if val(pool.m[n] if l > 0 else -pool.m[n]):
                            sat = True
                            break
                    nv += 0 if sat else 1
                viol[k] = nv
            res['removed_schema_clauses_violated_by_model'] = viol
            res['model_edges'] = sorted([list(n[1]), list(n[2])] for n in pool.names if n[0] == 'e' and pool.m[n] in ms)
            res['model_groups'] = [[list(w) for w in n[1:]] for n in pool.names
                                   if n[0] in ('g1', 'g2', 'g3') and pool.m[n] in ms]
        if r is False and proof:
            with open(proof, 'w') as f:
                for line in Sv.get_proof():
                    f.write(line + '\n')
            res['proof_file'] = proof
    json.dump(res, open(out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k not in ('model_edges', 'model_groups')}), flush=True)


if __name__ == '__main__':
    main()
