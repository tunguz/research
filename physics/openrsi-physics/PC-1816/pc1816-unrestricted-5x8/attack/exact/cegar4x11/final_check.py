#!/usr/bin/env python3
"""Fresh, non-incremental re-solve of the exact-only 4x11 formula (track B2).

Formula = nonmax/graph_sat.py build(P, B, None, tri_extra=True, symbreak=False)
        + [unless --no-lex] nonmax/symbreak.py lex-leader clauses
        + every relabelled image (cegar.images) of every exactly certified core in STATE_JSON.
Nothing else (no provisional block) is added.  Before building, every core's certificate is
re-checked with track B1's standalone checker (check_certificates.check_certificate, matched
against the saved core).  Writes the DIMACS CNF and, with --proof, CaDiCaL's DRAT proof (gzipped),
and solves again with other python-sat solvers as a cross-check (--cross).

usage: final_check.py STATE_JSON [--no-lex] [--proof] [--cross glucose4,minisat22] [--out proof]
                      [--name P4B11_B2] [--time-limit SECONDS]
"""
import argparse
import gzip
import json
import os
import sys
import threading
import time

import b2util as U


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--no-lex', action='store_true')
    ap.add_argument('--proof', action='store_true')
    ap.add_argument('--cross', default='')
    ap.add_argument('--out', default=os.path.join(U.HERE, 'proof'))
    ap.add_argument('--name', default='P4B11_B2')
    ap.add_argument('--cert-dir', default=os.path.join(U.HERE, 'certificates'))
    ap.add_argument('--time-limit', type=float, default=0.0)
    a = ap.parse_args()
    from pysat.solvers import Solver
    import graph_sat as GS
    import symbreak
    import cegar as CG
    import check_certificates as CK

    st = json.load(open(a.state))
    P, B, tag = st['P'], st['B'], st['tag']
    cores = st['cores']
    for k, info in enumerate(st['core_info']):
        cert = json.load(open(os.path.join(a.cert_dir, info['cert_file'])))
        CK.check_certificate(cert, {tag: cores})
        assert cert['source']['core_index'] == k
    print(f'{len(cores)} certificates re-checked against their cores', flush=True)

    cnf, ids, V, cross = GS.build(P, B, None, True, False)
    clauses = [list(c) for c in cnf.clauses]

    def ev(u, v):
        u, v = CG.canon((tuple(u), tuple(v)))
        return ids.id(('e', u, v))

    nbase = len(clauses)
    if not a.no_lex:
        clauses += symbreak.clauses(P, ev, ids)
    nlex = len(clauses) - nbase
    nimg = 0
    for C in cores:
        for img in CG.images(U.edges_from_json(C), P):
            clauses.append([-ev(u, v) for u, v in img])
            nimg += 1
    nv = max(abs(l) for c in clauses for l in c)
    os.makedirs(a.out, exist_ok=True)
    name = a.name + ('_nolex' if a.no_lex else '')
    cnf_path = os.path.join(a.out, f'{name}.cnf.gz')
    with gzip.open(cnf_path, 'wt') as f:
        f.write(f'c PC-1816 track B2: 4x11 steered-basis model, exact cores only ({len(cores)} cores, '
                f'{"no lex" if a.no_lex else "lex-leader"})\n')
        f.write(f'p cnf {nv} {len(clauses)}\n')
        for c in clauses:
            f.write(' '.join(map(str, c)) + ' 0\n')
    info = {'state': os.path.relpath(a.state, U.HERE), 'P': P, 'B': B, 'cores': len(cores), 'lex': not a.no_lex,
            'vars': nv, 'clauses': len(clauses), 'base_clauses': nbase, 'lex_clauses': nlex,
            'image_clauses': nimg, 'cnf': os.path.relpath(cnf_path, U.HERE), 'runs': []}
    print(json.dumps({k: v for k, v in info.items() if k != 'runs'}), flush=True)

    def run(name_s, proof):
        t0 = time.time()
        s = Solver(name=name_s, bootstrap_with=clauses, with_proof=proof)
        timer = None
        if a.time_limit:
            timer = threading.Timer(a.time_limit, lambda: s.interrupt())
            timer.start()
            ok = s.solve_limited(expect_interrupt=True)
        else:
            ok = s.solve()
        if timer:
            timer.cancel()
        dt = time.time() - t0
        rec = {'solver': name_s, 'result': {True: 'SAT', False: 'UNSAT', None: 'interrupted'}[ok],
               'seconds': round(dt, 1)}
        if proof and ok is False:
            pr = s.get_proof()
            pth = os.path.join(a.out, f'{name}.drat.gz')
            with gzip.open(pth, 'wt') as f:
                for line in pr:
                    f.write(line.strip() + '\n')
            rec['proof'] = os.path.relpath(pth, U.HERE)
            rec['proof_lines'] = len(pr)
        if ok:
            edges, groups = GS.decode(s.get_model(), ids, V, cross)
            rec['model_edges'] = U.edges_json(U.canon_edges(edges))
            rec['model_groups'] = groups
        s.delete()
        print(json.dumps({k: v for k, v in rec.items() if not k.startswith('model')}), flush=True)
        return rec

    info['runs'].append(run('cadical195', a.proof))
    for sname in [x for x in a.cross.split(',') if x]:
        info['runs'].append(run(sname, False))
    with open(os.path.join(a.out, f'{name}.json'), 'w') as f:
        json.dump(info, f, indent=1)


if __name__ == '__main__':
    main()
