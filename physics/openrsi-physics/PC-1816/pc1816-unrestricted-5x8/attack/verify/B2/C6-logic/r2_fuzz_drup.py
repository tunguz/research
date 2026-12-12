#!/usr/bin/env python3
"""C6 (round 2): differential fuzzing of drup_check (my compile of drup_check.c) against a naive
Python reference of forward RUP checking without deletions, plus a brute-force soundness oracle.

For random small formulas (3-8 vars) and random proofs (valid RUP lemmas, random junk clauses,
duplicate literals, tautologies, deletions, empty-clause lines), compare drup_check's
  verdict, failing lemma index, refutation lemma index
with the reference, and check: VERIFIED  =>  formula UNSAT (brute force over all assignments).
"""
import gzip
import itertools
import json
import os
import random
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
EXE = os.path.join(HERE, 'drup_check_mine')
TMP = os.path.join(HERE, 'fuzz_tmp')


def up_conflict(clauses, assign):
    assign = dict(assign)
    while True:
        changed = False
        for c in clauses:
            unas = []
            sat = False
            for l in c:
                v = assign.get(abs(l))
                if v is None:
                    if l not in unas:
                        unas.append(l)
                elif v == (l > 0):
                    sat = True
                    break
            if sat:
                continue
            if not unas:
                return True
            if len(unas) == 1:
                assign[abs(unas[0])] = unas[0] > 0
                changed = True
        if not changed:
            return False


def is_taut(c):
    s = set(c)
    return any(-l in s for l in s)


def rup(db, c):
    a = {}
    for l in c:
        if abs(l) in a and a[abs(l)] != (l < 0):
            return True  # tautology (not reached: filtered earlier)
        a[abs(l)] = l < 0
    return up_conflict(db, a)


def reference(formula, proof):
    db = [c for c in formula if not is_taut(c)]
    refuted_at = 0 if up_conflict(db, {}) else -1
    nlem = 0
    fail_at = -1
    for kind, c in proof:
        if kind == 'd':
            continue
        nlem += 1
        if refuted_at >= 0:
            continue
        if is_taut(c):
            continue
        if len(c) == 0:
            fail_at = nlem  # not refuted yet -> empty clause not RUP
            break
        if not rup(db, c):
            fail_at = nlem
            break
        db.append(c)
        if up_conflict(db, {}):
            refuted_at = nlem
    verified = refuted_at >= 0 and fail_at < 0
    return verified, fail_at, refuted_at


def brute_unsat(formula, n):
    for bits in itertools.product([False, True], repeat=n):
        if all(any((bits[abs(l) - 1] if l > 0 else not bits[abs(l) - 1]) for l in c) for c in formula):
            return False
    return True


def rand_clause(rng, n, kmin=1, kmax=4):
    k = rng.randint(kmin, kmax)
    return [rng.choice([1, -1]) * rng.randint(1, n) for _ in range(k)]


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
    rng = random.Random(seed)
    os.makedirs(TMP, exist_ok=True)
    fcnf = os.path.join(TMP, 'f.cnf')
    fprf = os.path.join(TMP, 'p.drat')
    stats = {'cases': 0, 'agree': 0, 'mismatch': 0, 'verified': 0, 'unsound': 0, 'unsat_formulas': 0}
    examples = []
    for it in range(N):
        mode = sys.argv[3] if len(sys.argv) > 3 else 'dense'
        n = rng.randint(3, 8)
        if mode == 'dense':
            m = rng.randint(3, 40)
            formula = [rand_clause(rng, n, 1, 3) for _ in range(m)]
        else:  # 'sparse': longer clauses near the threshold, many SAT formulas, non-trivial proofs
            m = rng.randint(2, 6 * n)
            formula = [rand_clause(rng, n, 2, 4) for _ in range(m)]
        if rng.random() < 0.1:
            formula.append([])  # empty input clause sometimes
        unsat = brute_unsat(formula, n)
        stats['unsat_formulas'] += unsat
        # build proof: mostly valid RUP lemmas, plus noise
        proof = []
        db = [c for c in formula if not is_taut(c)]
        L = rng.randint(1, 30)
        for _ in range(L):
            r = rng.random()
            if r < 0.6:
                for _try in range(30):
                    c = rand_clause(rng, n, 0, 3)
                    if not is_taut(c) and (len(c) > 0 and rup(db, c)):
                        break
                proof.append(('a', c))
                if not is_taut(c) and len(c) > 0 and rup(db, c):
                    db.append(c)
            elif r < 0.7:
                proof.append(('a', rand_clause(rng, n, 0, 4)))
            elif r < 0.8:
                c = rand_clause(rng, n, 1, 2)
                proof.append(('a', c + c))  # duplicates
            elif r < 0.85:
                v = rng.randint(1, n)
                proof.append(('a', [v, -v] + rand_clause(rng, n, 0, 2)))  # tautology
            elif r < 0.95:
                proof.append(('d', rng.choice(formula) if formula else [1]))
            else:
                proof.append(('a', []))
        with open(fcnf, 'w') as f:
            f.write(f'p cnf {n} {len(formula)}\n')
            for c in formula:
                f.write(' '.join(map(str, c)) + (' ' if c else '') + '0\n')
        with open(fprf, 'w') as f:
            for kind, c in proof:
                f.write(('d ' if kind == 'd' else '') + ' '.join(map(str, c)) + (' ' if c else '') + '0\n')
        out = subprocess.run([EXE, fcnf, fprf], capture_output=True, text=True)
        txt = out.stdout
        dv = 's VERIFIED' in txt
        dfail = -1
        dref = -1
        for line in txt.splitlines():
            if line.startswith('c lemma '):
                dfail = int(line.split()[2])
            if line.startswith('c proof:'):
                dref = int(line.split('top-level conflict reached at lemma ')[1].split(';')[0])
        rv, rfail, rref = reference(formula, proof)
        stats['cases'] += 1
        same = (dv == rv) and (dfail == rfail) and (dref == rref)
        if same:
            stats['agree'] += 1
        else:
            stats['mismatch'] += 1
            if len(examples) < 5:
                examples.append({'formula': formula, 'proof': proof, 'drup': [dv, dfail, dref], 'ref': [rv, rfail, rref], 'stdout': txt})
        if dv:
            stats['verified'] += 1
            if not unsat:
                stats['unsound'] += 1
                if len(examples) < 10:
                    examples.append({'UNSOUND': True, 'formula': formula, 'proof': proof, 'stdout': txt})
    res = {'seed': seed, 'mode': sys.argv[3] if len(sys.argv) > 3 else 'dense', 'stats': stats, 'examples': examples}
    print(json.dumps(stats))
    with open(os.path.join(HERE, f'r2_fuzz_drup_seed{seed}_' + (sys.argv[3] if len(sys.argv) > 3 else 'dense') + '.json'), 'w') as f:
        json.dump(res, f, indent=1)


if __name__ == '__main__':
    main()
