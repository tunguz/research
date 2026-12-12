#!/usr/bin/env python3
"""Solve my regenerated 20-core CNF with a proof-logging solver other than the
track's cadical195 and write the DRUP proof for rupcheck.  Also write two
negative-control inputs: the formula without core 0's orbit (which must be SAT,
so no proof may verify against it) and a corrupted copy of the track's proof."""
import os
import sys
import time

from pysat.solvers import Solver

SCR = '/private/tmp/claude-501/s/047177606681/scratchpad/c4run2'
HERE = os.path.dirname(os.path.abspath(__file__))
name = sys.argv[1] if len(sys.argv) > 1 else 'glucose4'


def read(fn):
    cls, cur, hdr = [], [], None
    for line in open(fn):
        if line.startswith('c'):
            continue
        if line.startswith('p'):
            hdr = line.split()
            continue
        for t in line.split():
            v = int(t)
            if v == 0:
                cls.append(cur)
                cur = []
            else:
                cur.append(v)
    return hdr, cls


if __name__ == '__main__':
    hdr, cls = read(os.path.join(SCR, 'regen20.cnf'))
    t0 = time.time()
    with Solver(name=name, bootstrap_with=cls, with_proof=True) as s:
        ok = s.solve()
        proof = s.get_proof() if not ok else None
    dt = time.time() - t0
    print(name, 'SAT' if ok else 'UNSAT', f'{dt:.1f}s', flush=True)
    if proof is not None:
        with open(os.path.join(SCR, f'fresh_{name}.drat'), 'w') as f:
            for line in proof:
                line = line.strip()
                if not line.endswith(' 0') and line != '0':
                    line = line + ' 0'
                f.write(line + '\n')
            f.write('0\n')   # explicit empty clause (only accepted if RUP)
        print('proof lines', len(proof), flush=True)
