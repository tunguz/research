#!/usr/bin/env python3
"""C5 check D: are the mutated clauses really unsound, and does check_closure_cnf.py reject every unsound mutation?
 1. the 7 control clauses of negative_controls.json (and their original clauses): own numerical semantic search
    (semtest.py) for a realization falsifying each clause.
 2. campaign: own random mutations (exponent shift, literal drop, vertex change, sign flip) of random clauses of
    every closure schema of P4B11_M1; each mutated clause is run through the checker under test
    (check_closure_cnf.py --no-distinct on a one-clause CNF) and through the semantic search.  Original clauses
    are also searched (sanity: the tester must find no witness for valid clauses).
Writes d_semantics.json (checkpointed)."""
import json
import os
import random
import subprocess
import sys
import time

os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c5util as U
import semtest as S

SRC = os.path.join(U.PROOF, 'P4B11_M1')
CHECK = os.path.join(U.TRACK, 'check_closure_cnf.py')
OUTF = os.path.join(U.OUT, 'd_semantics.json')
V = lambda x, i: (x, i)
CONTROLS = {
    'mutate_trans': [(-1, ('P', V(0, 2), V(1, 2), 1)), (-1, ('R', V(0, 2), V(1, 1), 3)), (1, ('R', V(1, 1), V(1, 2), 3))],
    'mutate_pole': [(-1, ('R', V(0, 0), V(2, 1), 3)), (-1, ('R', V(0, 1), V(2, 1), 2)), (1, ('P', V(0, 2), V(2, 1), 1))],
    'mutate_perp': [(-1, ('H', V(2, 1), 0, V(0, 2), V(3, 2), 2)), (-1, ('H', V(2, 2), -2, V(0, 2), V(3, 2), 2)),
                    (-1, ('I', V(0, 2), V(3, 2))), (1, ('P', V(2, 1), V(2, 2), -1))],
    'mutate_chain': [(-1, ('P', V(0, 2), V(1, 2), 1)), (-1, ('P', V(0, 1), V(0, 2), -3)), (1, ('P', V(0, 1), V(1, 2), -3))],
    'perp_without_independence': [(-1, ('H', V(0, 1), 0, V(0, 0), V(1, 0), -2)), (-1, ('H', V(0, 1), 1, V(0, 0), V(1, 0), -2)),
                                  (1, ('E', V(0, 1)))],
    'mutate_eigR_wrong_eigenvector': [(-1, ('E', V(0, 2))), (-1, ('R', V(0, 0), V(0, 1), -3)), (1, ('R', V(0, 0), V(0, 1), -2))],
    'eigR_without_E': [(-1, ('R', V(0, 0), V(0, 1), -3)), (1, ('R', V(0, 0), V(0, 1), -2))],
}
ORIGINALS = {
    'mutate_trans': [(-1, ('P', V(0, 2), V(1, 2), 0)), (-1, ('R', V(0, 2), V(1, 1), 3)), (1, ('R', V(1, 1), V(1, 2), 3))],
    'mutate_pole': [(-1, ('R', V(0, 0), V(2, 1), 2)), (-1, ('R', V(0, 1), V(2, 1), 2)), (1, ('P', V(0, 2), V(2, 1), 1))],
    'mutate_perp': [(-1, ('H', V(2, 1), 0, V(0, 2), V(3, 2), 2)), (-1, ('H', V(2, 2), -2, V(0, 2), V(3, 2), 2)),
                    (-1, ('I', V(0, 2), V(3, 2))), (1, ('P', V(2, 1), V(2, 2), -2))],
    'mutate_chain': [(-1, ('P', V(0, 2), V(1, 2), 0)), (-1, ('P', V(0, 1), V(0, 2), -3)), (1, ('P', V(0, 1), V(1, 2), -3))],
    'perp_without_independence': [(-1, ('H', V(0, 1), 0, V(0, 0), V(1, 0), -2)), (-1, ('H', V(0, 1), 1, V(0, 0), V(1, 0), -2)),
                                  (-1, ('I', V(0, 0), V(1, 0))), (1, ('E', V(0, 1)))],
    'mutate_eigR_wrong_eigenvector': [(-1, ('E', V(0, 0))), (-1, ('R', V(0, 0), V(0, 1), -3)), (1, ('R', V(0, 0), V(0, 1), -2))],
}
VERTS = [(x, i) for x in range(4) for i in range(3)]


def checker_on(clause_lits, sec, tag):
    name = os.path.join(U.TMP, 'D_one_' + tag)
    U.write_cnf(name + '.cnf.gz', [clause_lits])
    json.dump([[sec, 1]], open(name + '.sections.json', 'w'))
    if not os.path.exists(name + '.varmap.json.gz'):
        os.symlink(SRC + '.varmap.json.gz', name + '.varmap.json.gz')
    r = subprocess.run([U.PY, CHECK, name, '--no-distinct'], capture_output=True, text=True)
    lines = r.stdout.strip().splitlines() or ['']
    return r.returncode == 0, lines[-1][:160]


def mutate(facts, rnd):
    """facts: list of (sign, fact). returns (op, new facts) or None."""
    op = rnd.choice(['shift', 'shift', 'drop', 'vertex', 'vertex', 'sign'])
    fs = [list(x) for x in facts]
    t = rnd.randrange(len(fs))
    s, f = fs[t]
    f = list(f)
    if op == 'shift':
        slots = {'R': [3], 'P': [3], 'H': [2, 5]}.get(f[0], [])
        if not slots:
            return None
        k = rnd.choice(slots)
        f[k] += rnd.choice([-1, 1])
    elif op == 'drop':
        if len(fs) < 2:
            return None
        del fs[t]
        return op, [(a, tuple(b)) for a, b in fs]
    elif op == 'vertex':
        slots = {'R': [1, 2], 'P': [1, 2], 'E': [1], 'I': [1, 2], 'H': [1, 3, 4]}[f[0]]
        k = rnd.choice(slots)
        f[k] = rnd.choice([v for v in VERTS if v != f[k]])
    elif op == 'sign':
        s = -s
    fs[t] = [s, tuple(f)]
    return op, [(a, tuple(b)) for a, b in fs]


def encode(facts, inv):
    lits = []
    for s, f in facts:
        try:
            o = U.fact_to_obj(f)
        except Exception:
            return None
        if o not in inv:
            return None
        lits.append(s * inv[o])
    if len(set(abs(l) for l in lits)) != len(lits):
        return None
    return lits


def main():
    t0 = time.time()
    cl, secs, vm, inv = U.load(SRC)
    rg = U.sec_ranges(secs)
    out = {'controls': {}, 'control_originals': {}, 'campaign': [], 'originals_sanity': []}
    for k, c in CONTROLS.items():
        out['controls'][k] = S.search(c, restarts=12, seed=1, stop_on_witness=False)
        out['controls'][k]['n_witness_restarts_note'] = 'restarts=12, no early stop'
        print('control', k, out['controls'][k]['verdict'], out['controls'][k]['max_margin_at_solutions'], flush=True)
    for k, c in ORIGINALS.items():
        out['control_originals'][k] = S.search(c, restarts=8, seed=2, stop_on_witness=True)
        print('original', k, out['control_originals'][k]['verdict'], flush=True)
    json.dump(out, open(OUTF, 'w'), indent=1, default=str)
    rnd = random.Random(424242)
    per = int(os.environ.get('C5_PER_SCHEMA', '20'))
    schemas = [s for s in rg if s.startswith('closure:')]
    for sec in schemas:
        a, b = rg[sec]
        # sanity: originals
        for _ in range(3):
            idx = rnd.randrange(a, b)
            facts = [(1 if l > 0 else -1, U.obj_to_fact(vm[abs(l)])) for l in cl[idx]]
            r = S.search(facts, restarts=5, seed=rnd.randrange(10 ** 6))
            out['originals_sanity'].append({'section': sec, 'clause': facts, 'verdict': r['verdict']})
        made = 0
        tries = 0
        while made < per and tries < 50 * per:
            tries += 1
            idx = rnd.randrange(a, b)
            facts = [(1 if l > 0 else -1, U.obj_to_fact(vm[abs(l)])) for l in cl[idx]]
            m = mutate(facts, rnd)
            if m is None:
                continue
            op, nf = m
            lits = encode(nf, inv)
            if lits is None or set(lits) == set(cl[idx]):
                continue
            made += 1
            acc, msg = checker_on(lits, sec, 'w')
            r = S.search(nf, restarts=6, seed=rnd.randrange(10 ** 6))
            rec = {'section': sec, 'op': op, 'original': facts, 'mutated': nf, 'checker_accepts': acc,
                   'checker_msg': msg, 'semantic': r['verdict'], 'witness': r['witness'],
                   'max_margin_at_solutions': r['max_margin_at_solutions'], 'min_premise_residual': r['min_premise_residual']}
            out['campaign'].append(rec)
            print(sec, op, 'ACCEPT' if acc else 'reject', '|', r['verdict'][:60], flush=True)
        json.dump(out, open(OUTF, 'w'), indent=1, default=str)
    # summary
    summ = {}
    for rec in out['campaign']:
        unsound = rec['semantic'].startswith('UNSOUND')
        key = ('accepted' if rec['checker_accepts'] else 'rejected') + '&' + ('unsound' if unsound else 'no-witness')
        summ[key] = summ.get(key, 0) + 1
    out['campaign_summary'] = summ
    out['accepted_and_unsound'] = [r for r in out['campaign'] if r['checker_accepts'] and r['semantic'].startswith('UNSOUND')]
    out['originals_with_witness'] = [r for r in out['originals_sanity'] if r['verdict'].startswith('UNSOUND')]
    out['seconds'] = round(time.time() - t0, 1)
    json.dump(out, open(OUTF, 'w'), indent=1, default=str)
    print('summary', summ, 'accepted&unsound', len(out['accepted_and_unsound']),
          'originals with witness', len(out['originals_with_witness']), out['seconds'])


if __name__ == '__main__':
    main()
