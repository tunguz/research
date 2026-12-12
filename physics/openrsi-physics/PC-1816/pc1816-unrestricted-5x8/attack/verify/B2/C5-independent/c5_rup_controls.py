#!/usr/bin/env python3
"""Negative controls for the verifier's RUP checker (c5_rup_check.py) on replicate rep_cadical195_s1.

A: formula with the whole relabelling orbit of one exact core removed (+ the original proof);
   the reduced formula is also solved with glucose3 (if SAT, the proof cannot be valid for it).
B: proof truncated (last 10% of lemma lines removed, including the empty clause).
C: one lemma corrupted (sign of its first literal flipped) at the 50,000th lemma line.
Each control must be REJECTED.  Runs the checker sequentially (one process at a time).
"""
import gzip
import json
import os
import subprocess
import sys
import threading

HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable
RUN = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/cegar4x11/runs/rep_cadical195_s1'
CNF = os.path.join(RUN, 'proof', 'P4B11_rep_cadical195_s1.cnf.gz')
DRAT = os.path.join(RUN, 'proof', 'P4B11_rep_cadical195_s1.drat.gz')
OUT = os.path.join(HERE, 'rup_controls')


def read_cnf(p):
    cls = []
    with gzip.open(p, 'rt') as f:
        for line in f:
            if line[0] in 'cp':
                continue
            cls.append([int(x) for x in line.split()][:-1])
    return cls


def write_cnf(p, cls, nv=5554):
    with gzip.open(p, 'wt') as f:
        f.write(f'p cnf {nv} {len(cls)}\n')
        for c in cls:
            f.write(' '.join(map(str, c)) + ' 0\n')


def check(cnf, drat):
    r = subprocess.run([PY, os.path.join(HERE, 'c5_rup_check.py'), cnf, drat, '--time-limit', '600'],
                       capture_output=True, text=True)
    return json.loads(r.stdout.strip().splitlines()[-1])


def main():
    os.makedirs(OUT, exist_ok=True)
    sys.path.insert(0, HERE)
    sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/nonmax')
    import c5_cnf_rebuild as CR
    import graph_sat as GS
    from pysat.solvers import Solver
    res = {}
    cls = read_cnf(CNF)
    st = json.load(open(os.path.join(RUN, 'state.json')))
    _, ids, _, _ = GS.build(4, 11, None, True, False)
    maps = CR.group_maps(4)
    # A: remove the orbit of the core with the most images
    best = None
    for k, C in enumerate(st['cores']):
        Ce = [(tuple(u), tuple(v)) for u, v in C]
        imgs = {frozenset((min(m[u], m[v]), max(m[u], m[v])) for u, v in Ce) for m in maps}
        if best is None or len(imgs) > len(best[1]):
            best = (k, imgs)
    k, imgs = best
    drop = {tuple(sorted(-ids.obj2id[('e', u, v)] for u, v in img)) for img in imgs}
    redA = [c for c in cls if tuple(sorted(c)) not in drop]
    pA = os.path.join(OUT, 'A_drop_core_orbit.cnf.gz')
    write_cnf(pA, redA)
    s = Solver(name='glucose3', bootstrap_with=redA)
    timer = threading.Timer(300, lambda: s.interrupt())
    timer.start()
    ok = s.solve_limited(expect_interrupt=True)
    timer.cancel()
    s.delete()
    res['A_drop_core_orbit'] = {'core_index': k, 'clauses_removed': len(cls) - len(redA),
                                'reduced_formula_glucose3': {True: 'SAT', False: 'UNSAT', None: 'interrupted'}[ok],
                                'checker': check(pA, DRAT)}
    print(json.dumps(res['A_drop_core_orbit']), flush=True)
    # B and C: modified proofs
    lines = gzip.open(DRAT, 'rt').read().splitlines()
    add_idx = [i for i, l in enumerate(lines) if l and l[0] != 'd']
    cut = add_idx[int(0.9 * len(add_idx))]
    pB = os.path.join(OUT, 'B_truncated.drat.gz')
    with gzip.open(pB, 'wt') as f:
        f.write('\n'.join(l for i, l in enumerate(lines[:cut])) + '\n')
    res['B_truncated'] = {'kept_lines': cut, 'checker': check(CNF, pB)}
    print(json.dumps(res['B_truncated']), flush=True)
    j = add_idx[49_999]
    lits = lines[j].split()
    lits[0] = str(-int(lits[0]))
    mod = list(lines)
    mod[j] = ' '.join(lits)
    pC = os.path.join(OUT, 'C_corrupted.drat.gz')
    with gzip.open(pC, 'wt') as f:
        f.write('\n'.join(mod) + '\n')
    res['C_corrupted'] = {'line': j + 1, 'checker': check(CNF, pC)}
    print(json.dumps(res['C_corrupted']), flush=True)
    json.dump(res, open(os.path.join(HERE, 'c5_rup_controls.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
