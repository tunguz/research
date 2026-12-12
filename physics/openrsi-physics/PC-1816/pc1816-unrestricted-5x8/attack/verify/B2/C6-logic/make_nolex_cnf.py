#!/usr/bin/env python3
"""Probe: write B1's CNF with the 1,145 symbreak lex-leader clauses removed (positions 16362..17506,
as established clause-by-clause by audit_B1_cnf.py), to test whether B1's DRAT proof depends on them.
usage: make_nolex_cnf.py OUT_CNF_GZ"""
import gzip, sys
SRC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/certify/sat_proof/P4B11_exact.cnf.gz'
NB, NL = 16362, 1145
with gzip.open(SRC, 'rt') as f:
    lines = [l for l in f if not l.startswith('c')]
hdr, cls = lines[0].split(), lines[1:]
assert len(cls) == int(hdr[3])
keep = cls[:NB] + cls[NB + NL:]
with gzip.open(sys.argv[1], 'wt') as f:
    f.write(f'p cnf {hdr[2]} {len(keep)}\n')
    f.writelines(keep)
print(len(cls), len(keep))
