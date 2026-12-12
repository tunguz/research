#!/usr/bin/env python3
"""Negative controls for the track-M1 checkers (run on the 4x11 closure-only proof files).

 1. check_closure_cnf.py must REJECT a CNF in which one closure clause is replaced by an unsound
    mutation (several mutation types: wrong exponent in trans / pole / perp, dropped independence
    literal of a cross-setting perp clause, chain with wrong exponent, eigR without E premise).
 2. lex_premise_m1.py must report NON-invariance when one closure clause is deleted (asymmetric set),
    and when one blocking clause that is not an image of any core is added to the lazy section.
 3. drup_check must reject the proof when the closure section is removed from the CNF.
Writes negative_controls.json.
"""
import gzip
import json
import os
import random
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable
SRC = os.path.join(HERE, 'proof', 'P4B11_M1')
TMP = os.path.join(HERE, 'logs', 'negctl')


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


def write(name, clauses, sections):
    nv = max(abs(l) for c in clauses for l in c)
    with gzip.open(name + '.cnf.gz', 'wt') as f:
        f.write(f'p cnf {nv} {len(clauses)}\n')
        for c in clauses:
            f.write(' '.join(map(str, c)) + ' 0\n')
    json.dump(sections, open(name + '.sections.json', 'w'))
    shutil.copy(SRC + '.varmap.json.gz', name + '.varmap.json.gz')
    if os.path.exists(SRC + '.json'):
        shutil.copy(SRC + '.json', name + '.json')


def section_range(sections, sec):
    pos = 0
    for s, n in sections:
        if s == sec:
            return pos, pos + n
        pos += n
    raise KeyError(sec)


def main():
    os.makedirs(TMP, exist_ok=True)
    clauses, sections = read(SRC)
    vm = {int(k): v for k, v in json.load(gzip.open(SRC + '.varmap.json.gz', 'rt')).items()}
    inv = {}
    for i, o in vm.items():
        inv[json.dumps(o)] = i
    rng = random.Random(7)
    results = {}

    def run_closure_check(name):
        r = subprocess.run([PY, os.path.join(HERE, 'check_closure_cnf.py'), name, '--no-distinct'],
                           capture_output=True, text=True)
        return r.returncode, (r.stdout.strip().splitlines() or [''])[-1][:200]

    # --- 1. mutations of closure clauses
    def mutate(kind):
        cl = [list(c) for c in clauses]
        a, b = section_range(sections, 'closure:' + kind)
        idx = rng.randrange(a, b)
        c = cl[idx]
        # find a literal whose object carries an exponent and shift it
        for t, l in enumerate(c):
            o = vm[abs(l)]
            if o[0] in ('R', 'P') and o[0] != 'e':
                o2 = list(o)
                o2[3] = o2[3] + 1 if abs(o2[3] + 1) <= 3 else o2[3] - 1
                key = json.dumps(o2)
                if key in inv:
                    c[t] = inv[key] if l > 0 else -inv[key]
                    return cl, idx
        return None, idx

    for kind in ('trans', 'pole', 'perp', 'chain'):
        cl, idx = mutate(kind)
        if cl is None:
            results[f'mutate_{kind}'] = 'no mutable literal found'
            continue
        name = os.path.join(TMP, f'mut_{kind}')
        write(name, cl, sections)
        rc, msg = run_closure_check(name)
        results[f'mutate_{kind}'] = {'rejected': rc != 0, 'message': msg}
    # dropped independence literal in a cross-setting perp clause
    cl = [list(c) for c in clauses]
    a, b = section_range(sections, 'closure:perp')
    for idx in range(a, b):
        lits = cl[idx]
        Il = [l for l in lits if vm[abs(l)][0] == 'I']
        if Il:
            cl[idx] = [l for l in lits if l not in Il]
            break
    name = os.path.join(TMP, 'mut_perp_noind')
    write(name, cl, sections)
    rc, msg = run_closure_check(name)
    results['perp_without_independence'] = {'rejected': rc != 0, 'message': msg}
    # eigR whose E premise sits on a vertex outside the pair (an exponent shift of eigR stays valid,
    # since eigR holds for every q != q'; so the eigR mutation moves the eigenvector premise instead)
    cl = [list(c) for c in clauses]
    a, b = section_range(sections, 'closure:eigR')
    c0 = cl[a]
    Elit = [l for l in c0 if vm[abs(l)][0] == 'E'][0]
    Rv = [vm[abs(l)] for l in c0 if vm[abs(l)][0] == 'R'][0]
    pair = {tuple(Rv[1]), tuple(Rv[2])}
    z = [w for w in [(x, i) for x in range(4) for i in range(3)] if w not in pair][0]
    cl[a] = [(-inv[json.dumps(['E', list(z)])] if l == Elit else l) for l in c0]
    name = os.path.join(TMP, 'mut_eigR_wrongE')
    write(name, cl, sections)
    rc, msg = run_closure_check(name)
    results['mutate_eigR_wrong_eigenvector'] = {'rejected': rc != 0, 'message': msg}
    # eigR without its E premise
    cl = [list(c) for c in clauses]
    a, b = section_range(sections, 'closure:eigR')
    cl[a] = [l for l in cl[a] if vm[abs(l)][0] != 'E']
    name = os.path.join(TMP, 'mut_eigR_noE')
    write(name, cl, sections)
    rc, msg = run_closure_check(name)
    results['eigR_without_E'] = {'rejected': rc != 0, 'message': msg}

    # --- 2. invariance controls
    st = os.path.join(HERE, 'runs', 'p4b11', 'state.json')
    cl = [list(c) for c in clauses]
    a, b = section_range(sections, 'closure:perp')
    del cl[a + 17]
    secs = [[s, n - 1 if s == 'closure:perp' else n] for s, n in sections]
    name = os.path.join(TMP, 'inv_drop')
    write(name, cl, secs)
    r = subprocess.run([PY, os.path.join(HERE, 'lex_premise_m1.py'), name, st], capture_output=True, text=True)
    results['invariance_after_dropping_one_closure_clause'] = {
        'premises_reported_hold': 'LEX-LEADER PREMISES HOLD' in r.stdout,
        'last_line': (r.stdout.strip().splitlines() or [''])[-1]}
    # a lazy clause that is not an image of any certified core (state has no cores)
    cl = [list(c) for c in clauses] + [[-inv[json.dumps(['e', [0, 0], [1, 0]])], -inv[json.dumps(['e', [0, 1], [2, 0]])]]]
    secs = [[s, n + 1 if s == 'lazy' else n] for s, n in sections]
    name = os.path.join(TMP, 'lazy_forged')
    write(name, cl, secs)
    r = subprocess.run([PY, os.path.join(HERE, 'lex_premise_m1.py'), name, st], capture_output=True, text=True)
    results['forged_lazy_clause'] = {'premises_reported_hold': 'LEX-LEADER PREMISES HOLD' in r.stdout,
                                     'last_line': (r.stdout.strip().splitlines() or [''])[-1]}

    # --- 3. DRAT proof against the CNF without the closure section
    keep = []
    pos = 0
    secs = []
    for s, n in sections:
        if not s.startswith('closure:'):
            keep += clauses[pos:pos + n]
            secs.append([s, n])
        pos += n
    name = os.path.join(TMP, 'no_closure')
    write(name, keep, secs)
    r = subprocess.run([os.path.join(HERE, 'drup_check'), name + '.cnf.gz', SRC + '.drat.gz'],
                       capture_output=True, text=True)
    results['drat_without_closure'] = {'verified': 's VERIFIED' in r.stdout,
                                       'last_line': (r.stdout.strip().splitlines() or [''])[-1]}
    ok = all((v.get('rejected', True) if isinstance(v, dict) else True) for k, v in results.items()
             if k.startswith('mutate') or k in ('perp_without_independence', 'eigR_without_E'))
    ok &= not results['invariance_after_dropping_one_closure_clause']['premises_reported_hold']
    ok &= not results['forged_lazy_clause']['premises_reported_hold']
    ok &= not results['drat_without_closure']['verified']
    results['all_controls_behave_as_expected'] = ok
    json.dump(results, open(os.path.join(HERE, 'negative_controls.json'), 'w'), indent=1)
    print(json.dumps(results, indent=1))


if __name__ == '__main__':
    main()
