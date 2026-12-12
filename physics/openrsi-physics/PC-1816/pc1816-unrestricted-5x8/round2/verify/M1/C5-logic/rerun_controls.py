#!/usr/bin/env python3
"""Adversarial re-run of track M1's negative controls (claim C5), writing ONLY into this folder.

Same mutations as exact5x8/negative_controls.py (same source files, same random seed 7, same code
path), plus the POSITIVE controls the original script lacks: the unmutated CNF written through the
same write() path must be accepted by check_closure_cnf.py, lex_premise_m1.py and drup_check.
Every checker's full stdout is kept in negctl/*.log.  Also re-creates the indep_rup control
(P3Ball_coinc_M1 minus the closure sections) that negative_controls.py does not contain.
"""
import gzip
import json
import os
import random
import shutil
import subprocess
import sys

OUT = os.path.dirname(os.path.abspath(__file__))
SRCDIR = os.path.abspath(os.path.join(OUT, '..', '..', '..', 'steered', 'exact5x8'))
PY = sys.executable
SRC = os.path.join(SRCDIR, 'proof', 'P4B11_M1')
TMP = os.path.join(OUT, 'negctl')
ENV = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1',
           VECLIB_MAXIMUM_THREADS='1')


def read(name):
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
    return clauses, json.load(open(name + '.sections.json'))


def write(name, clauses, sections, src=SRC):
    nv = max(abs(l) for c in clauses for l in c)
    with gzip.open(name + '.cnf.gz', 'wt') as f:
        f.write(f'p cnf {nv} {len(clauses)}\n')
        for c in clauses:
            f.write(' '.join(map(str, c)) + ' 0\n')
    json.dump(sections, open(name + '.sections.json', 'w'))
    shutil.copy(src + '.varmap.json.gz', name + '.varmap.json.gz')
    if os.path.exists(src + '.json'):
        shutil.copy(src + '.json', name + '.json')


def section_range(sections, sec):
    pos = 0
    for s, n in sections:
        if s == sec:
            return pos, pos + n
        pos += n
    raise KeyError(sec)


def run(cmd, logname):
    r = subprocess.run(cmd, capture_output=True, text=True, env=ENV)
    with open(os.path.join(TMP, logname + '.log'), 'w') as f:
        f.write('$ ' + ' '.join(cmd) + '\n' + r.stdout + '\n--- stderr ---\n' + r.stderr + f'\nreturncode {r.returncode}\n')
    return r


def main():
    os.makedirs(TMP, exist_ok=True)
    clauses, sections = read(SRC)
    vm = {int(k): v for k, v in json.load(gzip.open(SRC + '.varmap.json.gz', 'rt')).items()}
    inv = {json.dumps(o): i for i, o in vm.items()}
    rng = random.Random(7)
    res = {}

    def closure_check(name, tag):
        r = run([PY, os.path.join(SRCDIR, 'check_closure_cnf.py'), name, '--no-distinct'], 'closurecheck_' + tag)
        return {'rejected': r.returncode != 0, 'last_line': (r.stdout.strip().splitlines() or [''])[-1][:300]}

    # ---- positive control for check_closure_cnf / lex_premise / drup: unmutated copy via write()
    name = os.path.join(TMP, 'unmutated')
    write(name, [list(c) for c in clauses], sections)
    res['POSITIVE_closure_check_unmutated'] = closure_check(name, 'unmutated')

    mutated = {}

    def mutate(kind):
        cl = [list(c) for c in clauses]
        a, b = section_range(sections, 'closure:' + kind)
        idx = rng.randrange(a, b)
        c = cl[idx]
        orig = list(c)
        for t, l in enumerate(c):
            o = vm[abs(l)]
            if o[0] in ('R', 'P') and o[0] != 'e':
                o2 = list(o)
                o2[3] = o2[3] + 1 if abs(o2[3] + 1) <= 3 else o2[3] - 1
                key = json.dumps(o2)
                if key in inv:
                    c[t] = inv[key] if l > 0 else -inv[key]
                    return cl, idx, orig, list(c)
        return None, idx, orig, None

    def dec(c):
        return [('+' if l > 0 else '-', vm[abs(l)]) for l in c]

    for kind in ('trans', 'pole', 'perp', 'chain'):
        cl, idx, orig, new = mutate(kind)
        if cl is None:
            res[f'mutate_{kind}'] = 'no mutable literal found'
            continue
        name = os.path.join(TMP, f'mut_{kind}')
        write(name, cl, sections)
        res[f'mutate_{kind}'] = closure_check(name, f'mut_{kind}')
        mutated[f'mutate_{kind}'] = {'index': idx, 'original': dec(orig), 'mutated': dec(new)}
    cl = [list(c) for c in clauses]
    a, b = section_range(sections, 'closure:perp')
    for idx in range(a, b):
        lits = cl[idx]
        Il = [l for l in lits if vm[abs(l)][0] == 'I']
        if Il:
            orig = list(lits)
            cl[idx] = [l for l in lits if l not in Il]
            mutated['perp_without_independence'] = {'index': idx, 'original': dec(orig), 'mutated': dec(cl[idx])}
            break
    name = os.path.join(TMP, 'mut_perp_noind')
    write(name, cl, sections)
    res['perp_without_independence'] = closure_check(name, 'mut_perp_noind')
    cl = [list(c) for c in clauses]
    a, b = section_range(sections, 'closure:eigR')
    c0 = cl[a]
    Elit = [l for l in c0 if vm[abs(l)][0] == 'E'][0]
    Rv = [vm[abs(l)] for l in c0 if vm[abs(l)][0] == 'R'][0]
    pair = {tuple(Rv[1]), tuple(Rv[2])}
    z = [w for w in [(x, i) for x in range(4) for i in range(3)] if w not in pair][0]
    cl[a] = [(-inv[json.dumps(['E', list(z)])] if l == Elit else l) for l in c0]
    mutated['mutate_eigR_wrong_eigenvector'] = {'index': a, 'original': dec(c0), 'mutated': dec(cl[a])}
    name = os.path.join(TMP, 'mut_eigR_wrongE')
    write(name, cl, sections)
    res['mutate_eigR_wrong_eigenvector'] = closure_check(name, 'mut_eigR_wrongE')
    cl = [list(c) for c in clauses]
    a, b = section_range(sections, 'closure:eigR')
    orig = list(cl[a])
    cl[a] = [l for l in cl[a] if vm[abs(l)][0] != 'E']
    mutated['eigR_without_E'] = {'index': a, 'original': dec(orig), 'mutated': dec(cl[a])}
    name = os.path.join(TMP, 'mut_eigR_noE')
    write(name, cl, sections)
    res['eigR_without_E'] = closure_check(name, 'mut_eigR_noE')

    # ---- lex-premise: positive control and the two negative controls
    st = os.path.join(SRCDIR, 'runs', 'p4b11', 'state.json')

    def lexp(name, tag):
        r = run([PY, os.path.join(SRCDIR, 'lex_premise_m1.py'), name, st], 'lexpremise_' + tag)
        lines = r.stdout.strip().splitlines()
        return {'premises_reported_hold': 'LEX-LEADER PREMISES HOLD' in r.stdout,
                'step_lines': [l for l in lines if l[:2] in ('1.', '2.', '3.', '4.', '5.') and 'generator' not in l]
                + [l for l in lines if l.startswith('2. ALL')][:0],
                'false_generators': [l for l in lines if 'generator' in l and l.endswith('False')],
                'last_line': (lines or [''])[-1], 'returncode': r.returncode}

    res['POSITIVE_lexpremise_unmutated'] = lexp(os.path.join(TMP, 'unmutated'), 'unmutated')
    cl = [list(c) for c in clauses]
    a, b = section_range(sections, 'closure:perp')
    dropped = dec(cl[a + 17])
    del cl[a + 17]
    secs = [[s, n - 1 if s == 'closure:perp' else n] for s, n in sections]
    name = os.path.join(TMP, 'inv_drop')
    write(name, cl, secs)
    res['invariance_after_dropping_one_closure_clause'] = lexp(name, 'inv_drop')
    res['invariance_after_dropping_one_closure_clause']['dropped_clause'] = dropped
    cl = [list(c) for c in clauses] + [[-inv[json.dumps(['e', [0, 0], [1, 0]])], -inv[json.dumps(['e', [0, 1], [2, 0]])]]]
    secs = [[s, n + 1 if s == 'lazy' else n] for s, n in sections]
    name = os.path.join(TMP, 'lazy_forged')
    write(name, cl, secs)
    res['forged_lazy_clause'] = lexp(name, 'lazy_forged')
    res['forged_lazy_clause']['lazy_is_last_section'] = sections[-1][0] == 'lazy'

    # ---- drup_check: positive control (unmutated copy) and the closure-removed CNF
    drup = os.path.join(SRCDIR, 'drup_check')
    r = run([drup, os.path.join(TMP, 'unmutated') + '.cnf.gz', SRC + '.drat.gz'], 'drup_unmutated')
    res['POSITIVE_drup_unmutated'] = {'verified': 's VERIFIED' in r.stdout,
                                      'last_lines': r.stdout.strip().splitlines()[-2:]}
    keep, secs, pos = [], [], 0
    for s, n in sections:
        if not s.startswith('closure:'):
            keep += clauses[pos:pos + n]
            secs.append([s, n])
        pos += n
    name = os.path.join(TMP, 'no_closure')
    write(name, keep, secs)
    r = run([drup, name + '.cnf.gz', SRC + '.drat.gz'], 'drup_no_closure')
    res['drat_without_closure'] = {'verified': 's VERIFIED' in r.stdout, 'last_lines': r.stdout.strip().splitlines()[-3:]}
    # is the closure-free CNF satisfiable at all?  (if SAT, every sound checker must reject)
    from pysat.solvers import Solver
    with Solver(name='cadical195', bootstrap_with=keep) as s:
        res['no_closure_P4B11_cnf_satisfiable'] = s.solve()

    # ---- indep_rup control (re-created: P3Ball_coinc_M1 minus the closure sections)
    SRC3 = os.path.join(SRCDIR, 'proof', 'P3Ball_coinc_M1')
    cl3, sec3 = read(SRC3)
    keep3, secs3, pos = [], [], 0
    for s, n in sec3:
        if not s.startswith('closure:'):
            keep3 += cl3[pos:pos + n]
            secs3.append([s, n])
        pos += n
    name = os.path.join(TMP, 'noclosure_P3')
    write(name, keep3, secs3, src=SRC3)
    r = run([PY, os.path.join(SRCDIR, 'indep_rup.py'), name + '.cnf.gz', SRC3 + '.drat.gz'], 'indep_rup_noclosure_P3')
    res['indep_rup_noclosure_P3'] = {'stdout': r.stdout.strip().splitlines()[-2:], 'input_clauses': len(keep3)}
    r = run([PY, os.path.join(SRCDIR, 'indep_rup.py'), SRC3 + '.cnf.gz', SRC3 + '.drat.gz'], 'indep_rup_P3_original')
    res['POSITIVE_indep_rup_P3_original'] = {'stdout': r.stdout.strip().splitlines()[-1:]}
    with Solver(name='cadical195', bootstrap_with=keep3) as s:
        res['no_closure_P3coinc_cnf_satisfiable'] = s.solve()

    json.dump({'results': res, 'mutated_clauses': mutated}, open(os.path.join(OUT, 'rerun_controls.json'), 'w'), indent=1)
    print(json.dumps({'results': res, 'mutated_clauses': mutated}, indent=1))


if __name__ == '__main__':
    main()
