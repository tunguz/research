#!/usr/bin/env python3
"""Negative controls for drup_check (track B2): valid proofs must be accepted, broken ones rejected.

Small cases: a 2-variable UNSAT formula with a valid / empty-only / deletion-containing proof,
a satisfiable formula with a bogus lemma, a satisfiable formula with the valid proof of another
formula, pigeonhole PHP(6,5) with CaDiCaL's proof, with all lemmas removed, and with the first 30%
of lines removed.  Real case (main run): the proof against the CNF without any core images, the
proof against the CNF without the last core's images, a proof truncated to 80%, and a proof with
5000 lines removed in the middle.  Temporary files go to a fresh temporary directory.

usage: drup_negative_controls.py
"""
import gzip
import json
import os
import shutil
import subprocess
import tempfile

import b2util as U


def run(cnf, proof):
    r = subprocess.run([os.path.join(U.HERE, 'drup_check'), cnf, proof], capture_output=True, text=True)
    return 's VERIFIED' in r.stdout and 'NOT VERIFIED' not in r.stdout


def main():
    from pysat.examples.genhard import PHP
    from pysat.solvers import Solver
    T = tempfile.mkdtemp(prefix='b2drup_')
    w = lambda n, s: open(os.path.join(T, n), 'w').write(s)
    p = lambda n: os.path.join(T, n)
    w('unsat.cnf', 'p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n')
    w('good.drat', '2 0\n0\n')
    w('short.drat', '0\n')
    w('sat.cnf', 'p cnf 3 1\n1 2 3 0\n')
    w('bad.drat', '1 0\n0\n')
    w('sat2.cnf', 'p cnf 2 3\n1 2 0\n-1 2 0\n1 -2 0\n')
    w('del.drat', 'd 1 2 0\n2 0\n0\n')
    f = PHP(5)
    w('php.cnf', f'p cnf {f.nv} {len(f.clauses)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in f.clauses))
    s = Solver(name='cadical195', bootstrap_with=f.clauses, with_proof=True)
    assert s.solve() is False
    pr = [l.strip() for l in s.get_proof()]
    w('php.drat', '\n'.join(pr) + '\n')
    w('php_bad.drat', '\n'.join(l for l in pr if l.startswith('d') or l == '0') + '\n')
    w('php_cut.drat', '\n'.join(pr[int(0.3 * len(pr)):]) + '\n')
    info = json.load(open(os.path.join(U.HERE, 'proof', 'P4B11_B2.json')))
    st = json.load(open(os.path.join(U.HERE, 'state_fresh.json')))
    lines = gzip.open(os.path.join(U.HERE, 'proof', 'P4B11_B2.cnf.gz'), 'rt').read().splitlines()
    cls = [l for l in lines if not l.startswith(('p', 'c'))]
    nb = info['base_clauses'] + info['lex_clauses']
    w('nocores.cnf', f'p cnf {info["vars"]} {nb}\n' + '\n'.join(cls[:nb]) + '\n')
    last = st['core_info'][-1]['images_blocked']
    keep = cls[:len(cls) - last]
    w('drop_last_core.cnf', f'p cnf {info["vars"]} {len(keep)}\n' + '\n'.join(keep) + '\n')
    real = os.path.join(U.HERE, 'proof', 'P4B11_B2.drat.gz')
    rpr = gzip.open(real, 'rt').read().splitlines()
    w('trunc.drat', '\n'.join(rpr[:int(0.8 * len(rpr))]) + '\n')
    mid = len(rpr) // 2
    w('hole.drat', '\n'.join(rpr[:mid] + rpr[mid + 5000:]) + '\n')
    realcnf = os.path.join(U.HERE, 'proof', 'P4B11_B2.cnf.gz')
    cases = [('unsat + valid proof', p('unsat.cnf'), p('good.drat'), True),
             ('unsat + empty clause only', p('unsat.cnf'), p('short.drat'), False),
             ('sat + bogus lemma', p('sat.cnf'), p('bad.drat'), False),
             ('sat + proof of another formula', p('sat2.cnf'), p('good.drat'), False),
             ('unsat + proof with deletion', p('unsat.cnf'), p('del.drat'), True),
             ('PHP(6,5) + CaDiCaL proof', p('php.cnf'), p('php.drat'), True),
             ('PHP(6,5) + lemmas removed', p('php.cnf'), p('php_bad.drat'), False),
             ('PHP(6,5) + first 30% removed', p('php.cnf'), p('php_cut.drat'), False),
             ('main proof vs CNF without core images', p('nocores.cnf'), real, False),
             ('main proof vs CNF without last core', p('drop_last_core.cnf'), real, False),
             ('main CNF + proof truncated to 80%', realcnf, p('trunc.drat'), False),
             ('main CNF + 5000 lines removed', realcnf, p('hole.drat'), False),
             ('main CNF + main proof', realcnf, real, True)]
    res = []
    for name, c, d, expect in cases:
        got = run(c, d)
        res.append({'case': name, 'expected_verified': expect, 'verified': got, 'as_expected': got == expect})
        print(f'{name:45s} expected {expect!s:5s} got {got!s:5s} {"OK" if got == expect else "MISMATCH"}', flush=True)
    shutil.rmtree(T)
    print(json.dumps({'cases': len(res), 'as_expected': sum(r['as_expected'] for r in res)}))


if __name__ == '__main__':
    main()
