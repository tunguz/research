#!/usr/bin/env python3
"""Write the 4x11 (or P x B) steered-basis CNF with only exactly certified sets blocked, solve it
with CaDiCaL 1.9.5 (pysat) with proof logging, and save CNF + DRAT proof (gzipped) so the UNSAT
answer can be checked offline with drat-trim (not available here).

usage: sat_proof.py STATE_JSON P B --extra exact_cegar_X4_state.json [--cert-tag P4] [--out sat_proof]
"""
import argparse
import gzip
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
NONMAX = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'nonmax'))
sys.path.insert(0, NONMAX)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('P', type=int)
    ap.add_argument('B', type=int)
    ap.add_argument('--extra', default='')
    ap.add_argument('--cert-tag', default='P4')
    ap.add_argument('--out', default='sat_proof')
    a = ap.parse_args()
    from pysat.solvers import Solver
    import graph_sat as GS
    import symbreak
    from cegar import images, canon
    cores = json.load(open(a.state))['cores']
    cdir = os.path.join(HERE, 'certificates')
    sel = [k for k in range(len(cores)) if os.path.exists(os.path.join(cdir, f'{a.cert_tag}_core{k:03d}.json'))]
    extra = json.load(open(a.extra))['cores'] if a.extra else []
    cnf, ids, V, cross = GS.build(a.P, a.B, None, True, False)
    clauses = list(cnf.clauses)

    def ev(u, v):
        u, v = canon((u, v))
        return ids.id(('e', u, v))

    clauses += symbreak.clauses(a.P, ev, ids)
    for C in [cores[k] for k in sel] + extra:
        C = [tuple(map(tuple, e)) for e in C]
        for img in images(C, a.P):
            clauses.append([-ev(u, v) for u, v in img])
    nv = max(abs(l) for c in clauses for l in c)
    outdir = os.path.join(HERE, a.out)
    os.makedirs(outdir, exist_ok=True)
    with gzip.open(os.path.join(outdir, f'P{a.P}B{a.B}_exact.cnf.gz'), 'wt') as f:
        f.write(f'p cnf {nv} {len(clauses)}\n')
        for c in clauses:
            f.write(' '.join(map(str, c)) + ' 0\n')
    t0 = time.time()
    s = Solver(name='cadical195', with_proof=True, bootstrap_with=clauses)
    ok = s.solve()
    dt = time.time() - t0
    proof = s.get_proof() if not ok else None
    if proof is not None:
        with gzip.open(os.path.join(outdir, f'P{a.P}B{a.B}_exact.drat.gz'), 'wt') as f:
            for line in proof:
                f.write(line.strip() + '\n')
    info = {'P': a.P, 'B': a.B, 'vars': nv, 'clauses': len(clauses), 'blocked_saved_cores': sel,
            'extra_sets': len(extra), 'result': 'SAT' if ok else 'UNSAT', 'seconds': round(dt, 1),
            'proof_lines': None if proof is None else len(proof), 'solver': 'CaDiCaL 1.9.5 via python-sat'}
    with open(os.path.join(outdir, f'P{a.P}B{a.B}_exact.json'), 'w') as f:
        json.dump(info, f, indent=1)
    print(json.dumps(info))


if __name__ == '__main__':
    main()
