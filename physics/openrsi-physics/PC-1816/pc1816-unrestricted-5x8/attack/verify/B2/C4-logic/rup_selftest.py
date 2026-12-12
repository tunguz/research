#!/usr/bin/env python3
"""Self-test of rup_minisat.py: small pigeonhole / random 3-SAT instances, CaDiCaL proofs.
Positive: UNSAT instance + its proof -> VERIFIED.  Negative: same proof against the formula with one
clause removed when that makes it SAT (checked) -> must be NOT VERIFIED; corrupted proof (a lemma
replaced by a non-implied clause) -> NOT VERIFIED; truncated proof -> NOT VERIFIED."""
import gzip
import json
import os
import random
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable
TMP = os.path.join(HERE, 'selftest_tmp')
os.makedirs(TMP, exist_ok=True)


def php(n):
    v = lambda p, h: p * n + h + 1
    cl = [[v(p, h) for h in range(n)] for p in range(n + 1)]
    for h in range(n):
        for p in range(n + 1):
            for q in range(p + 1, n + 1):
                cl.append([-v(p, h), -v(q, h)])
    return cl


def write(cl, path, header=True):
    nv = max(abs(l) for c in cl for l in c)
    with gzip.open(path, 'wt') as f:
        if header:
            f.write(f'p cnf {nv} {len(cl)}\n')
        for c in cl:
            f.write(' '.join(map(str, c)) + ' 0\n')


def run(f, p):
    r = subprocess.run([PY, os.path.join(HERE, 'rup_minisat.py'), f, p], capture_output=True, text=True)
    return json.loads(r.stdout.strip().splitlines()[-1])['verdict']


def main():
    from pysat.solvers import Solver
    rng = random.Random(1)
    out = []
    insts = [('php5', php(5)), ('php6', php(6))]
    for t in range(4):
        n = 40
        cl = [[rng.choice([-1, 1]) * x for x in rng.sample(range(1, n + 1), 3)] for _ in range(int(4.8 * n))]
        insts.append((f'rand{t}', cl))
    for name, cl in insts:
        s = Solver(name='cadical195', bootstrap_with=cl, with_proof=True)
        if s.solve():
            out.append({'inst': name, 'skip': 'SAT'})
            continue
        pr = [l.strip() for l in s.get_proof()]
        fpath, ppath = os.path.join(TMP, name + '.cnf.gz'), os.path.join(TMP, name + '.drat.gz')
        write(cl, fpath)
        with gzip.open(ppath, 'wt') as f:
            f.write('\n'.join(pr) + '\n')
        rec = {'inst': name, 'lemmas': sum(1 for l in pr if l and l[0] != 'd'), 'positive': run(fpath, ppath)}
        # negative 1: drop a clause that makes the formula SAT
        for i in rng.sample(range(len(cl)), len(cl)):
            w = cl[:i] + cl[i + 1:]
            with Solver(name='minisat22', bootstrap_with=w) as s2:
                if s2.solve():
                    wpath = os.path.join(TMP, name + '_weak.cnf.gz')
                    write(w, wpath)
                    rec['weakened_SAT_formula'] = run(wpath, ppath)
                    break
        # negative 2: truncated proof (drop the last 30% of lemma lines)
        lem_idx = [k for k, l in enumerate(pr) if l and l[0] != 'd']
        if len(lem_idx) > 3:
            cut = lem_idx[int(0.7 * len(lem_idx))]
            tpath = os.path.join(TMP, name + '_trunc.drat.gz')
            with gzip.open(tpath, 'wt') as f:
                f.write('\n'.join(pr[:cut]) + '\n')
            rec['truncated_proof'] = run(fpath, tpath)
        # negative 3: insert a non-implied lemma (a unit on a fresh-ish literal that is not implied)
        bad = None
        for x in range(1, max(abs(l) for c in cl for l in c) + 1):
            for sgn in (1, -1):
                with Solver(name='minisat22', bootstrap_with=cl) as s3:
                    st, _ = s3.propagate(assumptions=[-sgn * x])
                if st:
                    bad = sgn * x
                    break
            if bad:
                break
        if bad is not None:
            cpath = os.path.join(TMP, name + '_bad.drat.gz')
            with gzip.open(cpath, 'wt') as f:
                f.write(f'{bad} 0\n' + '\n'.join(pr) + '\n')
            rec['bad_unit_first'] = run(fpath, cpath)
        out.append(rec)
        print(rec, flush=True)
    json.dump(out, open(os.path.join(HERE, 'rup_selftest.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
