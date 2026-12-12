#!/usr/bin/env python3
"""Negative-control inputs for rupcheck (run2).
  ctl_minus0.cnf     : my regenerated 20-core formula WITHOUT core 0's orbit
                       (audit_c4 found it SAT with a verified model, so no proof
                       may verify against it)
  ctl_truncated.drat : the track's minimal proof cut to its first half
  ctl_badunit.drat   : the track's proof with a unit lemma '1 0' inserted at
                       addition #1000 (not RUP unless propagation forces it)
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import audit_c4 as A  # my own code  # noqa: E402

SCR = A.SCR

if __name__ == '__main__':
    cores = json.load(open(A.STATE))['cores']
    cnf, pool, V, cross = A.graph_sat.build(P=4, B=11, E=None, tri_extra=True, symbreak=False)

    def ev(u, v):
        if u > v:
            u, v = v, u
        return pool.id(('e', u, v))
    orb0 = {tuple(sorted(-ev(u, v) for (u, v) in img)) for img in A.my_orbit(cores[0])}
    hdr, cls = A.read_dimacs(os.path.join(SCR, 'regen20.cnf'))
    keep = [c for c in cls if c not in orb0]
    with open(os.path.join(SCR, 'ctl_minus0.cnf'), 'w') as f:
        f.write(f'p cnf {hdr[0]} {len(keep)}\n')
        for c in keep:
            f.write(' '.join(map(str, c)) + ' 0\n')
    print('minus0 clauses', len(keep), 'removed', len(cls) - len(keep))
    lines = open(os.path.join(SCR, 'minimal.drat')).read().splitlines()
    with open(os.path.join(SCR, 'ctl_truncated.drat'), 'w') as f:
        f.write('\n'.join(lines[:len(lines) // 2]) + '\n')
    out, adds = [], 0
    for ln in lines:
        if not ln.startswith('d'):
            adds += 1
            if adds == 1000:
                out.append('1 0')
        out.append(ln)
    with open(os.path.join(SCR, 'ctl_badunit.drat'), 'w') as f:
        f.write('\n'.join(out) + '\n')
    print('controls written')
