#!/usr/bin/env python3
"""Differential fuzz test of drup_check (C2 adversarial verification).

Random small CNFs + random / mutated DRAT proofs are checked by drup_check (compiled copy of
track B2's drup_check.c) and by a naive reference implementation of the same semantics
(forward RUP, deletions ignored, tautological lemmas skipped, accept iff a top-level unit-propagation
conflict is reached before any failing lemma).  The reference uses fixpoint unit propagation by full
clause scans, no watches.  Any case where drup_check says VERIFIED but the reference does not would be
a soundness bug; other disagreements are reported separately.

usage: fuzz_drup.py DRUP_BINARY NCASES SEED OUT_JSON [MAXNV (default 10; >10 uses 2-4-literal random clauses at ratio 3-6)]
"""
import json
import os
import random
import subprocess
import sys
import tempfile


def up(clauses, assign):
    """Naive unit propagation; returns None on conflict, else the extended assignment."""
    assign = dict(assign)
    changed = True
    while changed:
        changed = False
        for c in clauses:
            un = None
            nun = 0
            sat = False
            for l in c:
                v = assign.get(abs(l))
                if v is None:
                    nun += 1
                    un = l
                    if nun > 1:
                        break
                elif v == (l > 0):
                    sat = True
                    break
            if sat or nun > 1:
                continue
            if nun == 0:
                return None
            assign[abs(un)] = un > 0
            changed = True
    return assign


def norm(c):
    out = []
    for l in c:
        if l not in out:
            out.append(l)
    taut = any(-l in out for l in out)
    return out, taut


def reference(cnf, proof):
    db = []
    for c in cnf:
        n, t = norm(c)
        if not t:
            db.append(n)
    refuted_at = 0 if up(db, {}) is None else None
    nlem = 0
    fail = None
    for kind, c in proof:
        if kind == 'd':
            continue
        nlem += 1
        if refuted_at is not None:
            continue
        n, t = norm(c)
        if t:
            continue
        if not n:
            fail = nlem
            break
        a = {abs(l): (l < 0) for l in n}
        if up(db, a) is not None:
            fail = nlem
            break
        db.append(n)
        if up(db, {}) is None:
            refuted_at = nlem
    return {'verified': refuted_at is not None and fail is None, 'fail': fail, 'refuted_at': refuted_at}


def run_drup(binary, cnf, proof, nv, T):
    cp = os.path.join(T, 'f.cnf')
    pp = os.path.join(T, 'p.drat')
    with open(cp, 'w') as f:
        f.write(f'p cnf {nv} {len(cnf)}\n')
        for c in cnf:
            f.write(' '.join(map(str, c)) + ' 0\n')
    with open(pp, 'w') as f:
        for kind, c in proof:
            f.write(('d ' if kind == 'd' else '') + ' '.join(map(str, c + [0])) + '\n')
    r = subprocess.run([binary, cp, pp], capture_output=True, text=True)
    out = r.stdout
    ver = 's VERIFIED' in out and 'NOT VERIFIED' not in out
    fail = None
    refuted_at = None
    for line in out.splitlines():
        if line.startswith('c lemma ') and 'is not RUP' in line:
            fail = int(line.split()[2])
        if 'top-level conflict reached at lemma' in line:
            x = int(line.split('top-level conflict reached at lemma')[1].split(';')[0])
            refuted_at = None if x < 0 else x
    return {'verified': ver, 'fail': fail, 'refuted_at': refuted_at, 'rc': r.returncode}


def rand_clause(rng, nv, lo=1, hi=4):
    k = rng.randint(lo, hi)
    return [rng.choice([-1, 1]) * rng.randint(1, nv) for _ in range(k)]


def resolvent(rng, db):
    for _ in range(20):
        a, b = rng.choice(db), rng.choice(db)
        piv = [l for l in a if -l in b]
        if piv:
            p = rng.choice(piv)
            r = [l for l in a if l != p] + [l for l in b if l != -p]
            rng.shuffle(r)
            return r
    return None


MAXNV = 10


def gen_case(rng):
    from pysat.solvers import Solver
    nv = rng.randint(2, MAXNV)
    if MAXNV >= 50:                      # random 3-SAT near/above threshold: longer proofs
        nv = rng.randint(20, MAXNV)
        m = int(rng.uniform(4.2, 5.5) * nv)
        cnf = [rand_clause(rng, nv, 3, 3) for _ in range(m)]
    elif MAXNV > 10:
        m = rng.randint(3 * nv, 6 * nv)
        cnf = [rand_clause(rng, nv, 2, 4) for _ in range(m)]
    else:
        m = rng.randint(1, 6 * nv)
        cnf = [rand_clause(rng, nv) for _ in range(m)]
    mode = rng.random()
    proof = []
    if mode < 0.45:
        s = Solver(name='cadical195', bootstrap_with=cnf, with_proof=True)
        res = s.solve()
        if res is False:
            for line in s.get_proof():
                t = line.split()
                if not t:
                    continue
                if t[0] == 'd':
                    proof.append(('d', [int(x) for x in t[1:-1]]))
                else:
                    proof.append(('a', [int(x) for x in t[:-1]]))
        s.delete()
        # mutate
        nmut = rng.choice([0, 0, 1, 1, 2, 3])
        for _ in range(nmut):
            op = rng.random()
            if op < 0.3 and proof:
                del proof[rng.randrange(len(proof))]
            elif op < 0.5 and proof:
                i = rng.randrange(len(proof))
                k, c = proof[i]
                if c:
                    j = rng.randrange(len(c))
                    c = list(c)
                    c[j] = -c[j]
                    proof[i] = (k, c)
            elif op < 0.7 and proof:
                i = rng.randrange(len(proof))
                k, c = proof[i]
                if c:
                    c = list(c)
                    del c[rng.randrange(len(c))]
                    proof[i] = (k, c)
            elif op < 0.85:
                proof.insert(rng.randint(0, len(proof)), ('a', rand_clause(rng, nv)))
            else:
                proof.insert(rng.randint(0, len(proof)), ('d', rng.choice(cnf)))
    else:
        db = [list(c) for c in cnf]
        L = rng.randint(0, 25)
        for _ in range(L):
            op = rng.random()
            if op < 0.55:
                r = resolvent(rng, db)
                c = r if r is not None else rand_clause(rng, nv)
                if rng.random() < 0.2 and len(c) > 1:
                    c = c[:-1]          # weaken -> may become non-RUP
                if rng.random() < 0.1:
                    c = c + [c[0]] if c else c   # duplicate literal
                proof.append(('a', c))
                db.append(c)
            elif op < 0.75:
                proof.append(('a', rand_clause(rng, nv)))
            elif op < 0.9:
                proof.append(('d', rng.choice(db)))
            else:
                proof.append(('a', []))
        if rng.random() < 0.7:
            proof.append(('a', []))
    return nv, cnf, proof


def main():
    global MAXNV
    binary, n, seed, outp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    if len(sys.argv) > 5:
        MAXNV = int(sys.argv[5])
    rng = random.Random(seed)
    T = tempfile.mkdtemp(prefix='c2fuzz_')
    stats = {'cases': 0, 'agree': 0, 'unsound_drup_accepts_ref_rejects': 0, 'drup_rejects_ref_accepts': 0,
             'detail_mismatch_same_verdict': 0, 'ref_verified': 0, 'ref_rejected': 0, 'examples': []}
    for i in range(n):
        nv, cnf, proof = gen_case(rng)
        ref = reference(cnf, proof)
        got = run_drup(binary, cnf, proof, nv, T)
        stats['cases'] += 1
        stats['ref_verified' if ref['verified'] else 'ref_rejected'] += 1
        same = (ref['verified'] == got['verified'])
        detail = (ref['fail'] == got['fail'] and ref['refuted_at'] == got['refuted_at'])
        if same and detail:
            stats['agree'] += 1
            continue
        if got['verified'] and not ref['verified']:
            stats['unsound_drup_accepts_ref_rejects'] += 1
        elif ref['verified'] and not got['verified']:
            stats['drup_rejects_ref_accepts'] += 1
        else:
            stats['detail_mismatch_same_verdict'] += 1
        if len(stats['examples']) < 10:
            stats['examples'].append({'cnf': cnf, 'proof': proof, 'ref': ref, 'drup': got})
    json.dump(stats, open(outp, 'w'), indent=1)
    print(json.dumps({k: v for k, v in stats.items() if k != 'examples'}))


if __name__ == '__main__':
    main()
