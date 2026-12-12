#!/usr/bin/env python3
"""Which exact cores does the 4x11 UNSAT actually need?  (track B2)

Each core's relabelled images are added with an activation literal; the formula (graph_sat base
+ lex-leader) is solved under assumptions.  Starting from the failed-assumption core, a
deletion pass drops every core whose removal keeps the formula UNSAT, giving a subset that is
minimal (irredundant): removing any single remaining core makes the formula satisfiable.
For each such removal the satisfying model is recorded (its minimized edge set necessarily
contains an image of the removed core).  Finally the minimal subset alone is re-solved from
scratch (no activation literals) with proof logging; the DRAT proof is written next to the
full one and can be checked with ./drup_check.

usage: core_usage.py STATE_JSON [--out core_usage.json]
"""
import argparse
import gzip
import json
import os
import time

import b2util as U


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--out', default=os.path.join(U.HERE, 'core_usage.json'))
    a = ap.parse_args()
    from pysat.solvers import Solver
    import graph_sat as GS
    import symbreak
    import cegar as CG
    st = json.load(open(a.state))
    P, B = st['P'], st['B']
    cnf, ids, V, cross = GS.build(P, B, None, True, False)
    base = [list(c) for c in cnf.clauses]

    def ev(u, v):
        u, v = CG.canon((tuple(u), tuple(v)))
        return ids.id(('e', u, v))

    base += symbreak.clauses(P, ev, ids)
    cores = [U.edges_from_json(C) for C in st['cores']]
    imgs = [list(CG.images(C, P)) for C in cores]
    act = [ids.id(('core_act', k)) for k in range(len(cores))]
    s = Solver(name='cadical195', bootstrap_with=base)
    for k in range(len(cores)):
        for img in imgs[k]:
            s.add_clause([-act[k]] + [-ev(u, v) for u, v in img])
    t0 = time.time()
    ok = s.solve(assumptions=act)
    assert ok is False
    core = sorted(set(s.get_core() or act))
    cur = [act.index(x) for x in core]
    log = [{'step': 'initial failed-assumption core', 'cores': cur, 'seconds': round(time.time() - t0, 1)}]
    print(log[-1], flush=True)
    witnesses = {}
    for k in list(cur):
        trial = [j for j in cur if j != k]
        t1 = time.time()
        ok = s.solve(assumptions=[act[j] for j in trial])
        dt = time.time() - t1
        if ok is False:
            fc = s.get_core()
            cur = sorted(set(trial) & set(act.index(x) for x in (fc or [act[j] for j in trial])))
            log.append({'step': f'drop core {k}', 'result': 'UNSAT (dropped)', 'now': cur, 'seconds': round(dt, 1)})
        else:
            edges, groups = GS.decode(s.get_model(), ids, V, cross)
            S = U.canon_edges(CG.minimize(edges, groups, P))
            witnesses[k] = {'edges': U.edges_json(S), 'groups': groups}
            log.append({'step': f'drop core {k}', 'result': 'SAT (needed)', 'seconds': round(dt, 1)})
        print(log[-1], flush=True)
    # irredundancy re-check for every kept core (cur may have shrunk after a witness was taken)
    needed = []
    for k in cur:
        ok = s.solve(assumptions=[act[j] for j in cur if j != k])
        needed.append((k, ok is True))
        if ok:
            edges, groups = GS.decode(s.get_model(), ids, V, cross)
            S = U.canon_edges(CG.minimize(edges, groups, P))
            witnesses[k] = {'edges': U.edges_json(S), 'groups': groups}
    s.delete()
    # fresh solve of the minimal subset with proof
    clauses = list(base)
    for k in cur:
        for img in imgs[k]:
            clauses.append([-ev(u, v) for u, v in img])
    nv = max(abs(l) for c in clauses for l in c)
    pdir = os.path.join(U.HERE, 'proof')
    cnf_path = os.path.join(pdir, 'P4B11_B2_minimal.cnf.gz')
    with gzip.open(cnf_path, 'wt') as f:
        f.write(f'p cnf {nv} {len(clauses)}\n')
        for c in clauses:
            f.write(' '.join(map(str, c)) + ' 0\n')
    t1 = time.time()
    s2 = Solver(name='cadical195', bootstrap_with=clauses, with_proof=True)
    ok = s2.solve()
    res = {'result': 'UNSAT' if ok is False else 'SAT', 'seconds': round(time.time() - t1, 1)}
    if ok is False:
        pr = s2.get_proof()
        with gzip.open(os.path.join(pdir, 'P4B11_B2_minimal.drat.gz'), 'wt') as f:
            for line in pr:
                f.write(line.strip() + '\n')
        res['proof_lines'] = len(pr)
    out = {'minimal_core_subset': cur, 'irredundant': all(n for _, n in needed),
           'needed_check': needed, 'log': log, 'witnesses_when_dropped': witnesses,
           'fresh_solve_minimal': res, 'cnf': os.path.relpath(cnf_path, U.HERE),
           'clauses': len(clauses), 'vars': nv}
    with open(a.out, 'w') as f:
        json.dump(out, f, indent=1)
    print(json.dumps({k: v for k, v in out.items() if k not in ('log', 'witnesses_when_dropped')}), flush=True)


if __name__ == '__main__':
    main()
