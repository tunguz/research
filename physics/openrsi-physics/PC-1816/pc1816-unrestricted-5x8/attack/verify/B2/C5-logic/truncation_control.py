#!/usr/bin/env python3
"""C5 verifier: decisive negative controls for drup_check on a replicate proof.
(1) proof cut just BEFORE the lemma at which drup_check reports the top-level conflict -> must be
    NOT VERIFIED (no lemma fails, but no conflict is reached);
(2) proof cut just AFTER that lemma -> must be VERIFIED;
(3) the CNF with ALL core-image clauses removed (base + lex only) + full proof -> must be NOT VERIFIED.
Runs both B2's binary and a binary rebuilt here from drup_check.c.
usage: truncation_control.py NAME REFUTED_AT OUT_JSON"""
import gzip, json, os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
B2 = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'exact', 'cegar4x11'))
name, at, outp = sys.argv[1], int(sys.argv[2]), sys.argv[3]
cnf = os.path.join(B2, 'runs', name, 'proof', f'P4B11_{name}.cnf.gz')
drat = os.path.join(B2, 'runs', name, 'proof', f'P4B11_{name}.drat.gz')
tmp = os.path.join(HERE, 'tmp_controls'); os.makedirs(tmp, exist_ok=True)
lines = gzip.open(drat, 'rt').read().splitlines()
cut_before = cut_after = None
n = 0
for k, l in enumerate(lines):
    if l.startswith('d'):
        continue
    n += 1
    if n == at:
        cut_before, cut_after = k, k + 1
        break
open(os.path.join(tmp, 'before.drat'), 'w').write('\n'.join(lines[:cut_before]) + '\n')
open(os.path.join(tmp, 'after.drat'), 'w').write('\n'.join(lines[:cut_after]) + '\n')
info = json.load(open(os.path.join(B2, 'runs', name, 'proof', f'P4B11_{name}.json')))
cl = [l for l in gzip.open(cnf, 'rt').read().splitlines() if not l.startswith(('c', 'p'))]
nb = info['base_clauses'] + info['lex_clauses']
open(os.path.join(tmp, 'noimg.cnf'), 'w').write(f'p cnf {info["vars"]} {nb}\n' + '\n'.join(cl[:nb]) + '\n')
cases = [('cut before conflict lemma', cnf, os.path.join(tmp, 'before.drat'), False),
         ('cut after conflict lemma', cnf, os.path.join(tmp, 'after.drat'), True),
         ('CNF without core images + full proof', os.path.join(tmp, 'noimg.cnf'), drat, False)]
res = []
for binname in (os.path.join(B2, 'drup_check'), os.path.join(HERE, 'drup_check_rebuilt')):
    for cname, c, d, expect in cases:
        r = subprocess.run([binname, c, d], capture_output=True, text=True)
        got = 's VERIFIED' in r.stdout and 'NOT VERIFIED' not in r.stdout
        res.append({'binary': os.path.relpath(binname, HERE), 'case': cname, 'expected_verified': expect,
                    'verified': got, 'as_expected': got == expect, 'stdout_tail': r.stdout.strip().splitlines()[-2:]})
        print(json.dumps(res[-1]), flush=True)
json.dump({'name': name, 'refuted_at': at, 'lemma_line_index': cut_before, 'cases': res}, open(outp, 'w'), indent=1)
for f in os.listdir(tmp):
    os.remove(os.path.join(tmp, f))
os.rmdir(tmp)
