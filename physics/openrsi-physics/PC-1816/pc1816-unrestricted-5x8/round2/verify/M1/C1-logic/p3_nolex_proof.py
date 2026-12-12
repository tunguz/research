#!/usr/bin/env python3
"""Without the lex-leader step: write a proved CNF minus its lex section (optionally plus the WLOG unit
e((0,0),(1,0)): every game has a cross edge, relabel it to settings 0,1 and outcomes 0,0), solve with
CaDiCaL producing a DRAT proof, and save both (then check with drup_check_mine and indep_rup.py).
usage: p3_nolex_proof.py NAME OUTBASE [--wlog-edge]
"""
import gzip
import json
import sys


def main():
    name, outb = sys.argv[1], sys.argv[2]
    from pysat.solvers import Solver
    sections = json.load(open(name + '.sections.json'))
    clauses = []
    with gzip.open(name + '.cnf.gz', 'rt') as f:
        cur = []
        for line in f:
            if line[0] in 'cp':
                continue
            for t in line.split():
                x = int(t)
                if x == 0:
                    clauses.append(cur)
                    cur = []
                else:
                    cur.append(x)
    keep, pos = [], 0
    for s, n in sections:
        if s != 'lex':
            keep += clauses[pos:pos + n]
        pos += n
    if '--wlog-edge' in sys.argv:
        vm = json.load(gzip.open(name + '.varmap.json.gz', 'rt'))
        eid = [int(k) for k, v in vm.items() if v == ['e', [0, 0], [1, 0]]]
        assert len(eid) == 1
        keep.append([eid[0]])
    nv = max(abs(l) for c in keep for l in c)
    with gzip.open(outb + '.cnf.gz', 'wt') as f:
        f.write(f'p cnf {nv} {len(keep)}\n')
        for c in keep:
            f.write(' '.join(map(str, c)) + ' 0\n')
    s = Solver(name='cadical195', bootstrap_with=keep, with_proof=True)
    ok = s.solve()
    out = {'clauses': len(keep), 'dropped_lex': len(clauses) - len(keep), 'result': 'SAT' if ok else 'UNSAT'}
    if not ok:
        pr = s.get_proof()
        with gzip.open(outb + '.drat.gz', 'wt') as f:
            for line in pr:
                f.write(line.strip() + '\n')
        out['proof_lines'] = len(pr)
    print(json.dumps(out))


if __name__ == '__main__':
    main()
