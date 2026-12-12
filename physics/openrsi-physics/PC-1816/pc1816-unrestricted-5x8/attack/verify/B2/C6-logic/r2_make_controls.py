#!/usr/bin/env python3
"""C6 (round 2): negative-control inputs for the two RUP checkers (files written to this folder).

 ctl_prefix_only.cnf.gz : B1's CNF restricted to graph_sat base + symbreak lex (no blocking clauses).
 ctl_noX4.cnf.gz        : B1's CNF without the 62,208 blocking clauses of the two X4 sets (the last
                          clauses written by sat_proof.py).
 ctl_mut_proof.drat.gz  : B1's proof with one literal dropped from lemma #2000 (the shortened lemma
                          is a strictly stronger clause; a sound checker should usually reject it).
B1's original proof is checked against the two control formulas; both checkers must say NOT VERIFIED.
"""
import gzip
import os

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
B1CNF = os.path.join(ROOT, 'attack/exact/certify/sat_proof/P4B11_exact.cnf.gz')
B1PRF = os.path.join(ROOT, 'attack/exact/certify/sat_proof/P4B11_exact.drat.gz')
HERE = os.path.dirname(os.path.abspath(__file__))
NPREFIX = 16362 + 1145
NX4 = 2 * 31104


def main():
    with gzip.open(B1CNF, 'rt') as f:
        lines = [l for l in f if l[0] not in 'cp']
    assert len(lines) == 370991
    hdr_nv = 5554
    for name, keep in [('ctl_prefix_only.cnf.gz', lines[:NPREFIX]), ('ctl_noX4.cnf.gz', lines[:-NX4])]:
        with gzip.open(os.path.join(HERE, name), 'wt') as g:
            g.write(f'p cnf {hdr_nv} {len(keep)}\n')
            g.writelines(keep)
        print(name, len(keep))
    k = 0
    done = False
    with gzip.open(B1PRF, 'rt') as f, gzip.open(os.path.join(HERE, 'ctl_mut_proof.drat.gz'), 'wt') as g:
        for line in f:
            if line[0] != 'd':
                k += 1
                t = line.split()
                if k >= 2000 and not done and len(t) > 2:
                    print(f'lemma {k} original:', ' '.join(t))
                    line = ' '.join(t[1:]) + '\n'
                    print(f'lemma {k} mutated :', line.strip())
                    done = True
            g.write(line)


if __name__ == '__main__':
    main()
