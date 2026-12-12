#!/usr/bin/env python3
"""C5 check C: discrimination of lex_premise_m1.py.
 1. own group action (setting permutations x outcome permutations, acting on e/R/P/E/I/H objects, written here)
    -> the closure set of P4B11_M1 is invariant; after deleting one closure clause it is not (for the track's
    deleted clause perp[a+17] and for clauses of other schemas picked by own RNG).
 2. run lex_premise_m1.py (the checker under test) on own mutated CNFs: one closure clause deleted (trans, pole,
    the track's perp+17), and a forged 3-literal blocking clause in the lazy section; plus the unmodified CNF.
Writes c_lex_controls.json."""
import json
import os
import random
import shutil
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c5util as U

SRC = os.path.join(U.PROOF, 'P4B11_M1')
STATE = os.path.join(U.TRACK, 'runs', 'p4b11', 'state.json')
LEX = os.path.join(U.TRACK, 'lex_premise_m1.py')
P = 4


def gens():
    out = []
    idp = list(range(P))
    for x in range(P):
        for (i, j) in ((0, 1), (1, 2)):
            rho = [[0, 1, 2] for _ in range(P)]
            rho[x][i], rho[x][j] = j, i
            out.append((idp, rho))
    for x in range(P - 1):
        p = idp[:]
        p[x], p[x + 1] = x + 1, x
        out.append((p, [[0, 1, 2] for _ in range(P)]))
    return out


def act_obj(o, pi, rho):
    vx = lambda w: (pi[w[0]], rho[w[0]][w[1]])
    k = o[0]
    if k == 'e':
        a, b = sorted((vx(o[1]), vx(o[2])))
        return ('e', a, b)
    if k == 'R':
        a, b = sorted((vx(o[1]), vx(o[2])))
        return ('R', a, b, o[3])
    if k == 'P':
        a, b, kk = vx(o[1]), vx(o[2]), o[3]
        if a > b:
            a, b, kk = b, a, -kk
        return ('P', a, b, kk)
    if k == 'E':
        return ('E', vx(o[1]))
    if k == 'I':
        a, b = sorted((vx(o[1]), vx(o[2])))
        return ('I', a, b)
    if k == 'H':
        a, m, b, c, j = vx(o[1]), o[2], vx(o[3]), vx(o[4]), o[5]
        if b < c:
            return ('H', a, m, b, c, j)
        return ('H', a, m + j, c, b, -j)
    raise ValueError(o)


def invariant(clset, vm, inv):
    res = []
    for pi, rho in gens():
        img = set()
        for c in clset:
            img.add(frozenset((1 if l > 0 else -1) * inv[act_obj(vm[abs(l)], pi, rho)] for l in c))
        res.append(img == clset)
    return res


def write_variant(name, clauses, secs, nv):
    U.write_cnf(name + '.cnf.gz', clauses, nv)
    json.dump(secs, open(name + '.sections.json', 'w'))
    shutil.copy(SRC + '.varmap.json.gz', name + '.varmap.json.gz')
    shutil.copy(SRC + '.json', name + '.json')


def run_lex(name):
    t0 = time.time()
    r = subprocess.run([U.PY, LEX, name, STATE], capture_output=True, text=True)
    lines = r.stdout.strip().splitlines() or ['']
    inv_line = [l for l in lines if l.startswith('2. ALL GENERATORS')]
    lazy_line = [l for l in lines if l.startswith('3. lazy')]
    return {'rc': r.returncode, 'last_line': lines[-1], 'invariance_line': inv_line[:1], 'lazy_line': lazy_line[:1],
            'stderr_tail': r.stderr.strip().splitlines()[-2:], 'seconds': round(time.time() - t0, 1)}


def main():
    cl, secs, vm, inv = U.load(SRC)
    nv = U.header_nv(SRC + '.cnf.gz')
    rg = U.sec_ranges(secs)
    clos_idx = [i for s, (a, b) in rg.items() if s.startswith('closure:') for i in range(a, b)]
    clos = [frozenset(cl[i]) for i in clos_idx]
    S = set(clos)
    out = {'closure_clauses': len(clos_idx), 'distinct': len(S)}
    t0 = time.time()
    out['own_invariance_original'] = invariant(S, vm, inv)
    print('orig invariant', out['own_invariance_original'], round(time.time() - t0, 1), flush=True)
    rnd = random.Random(20261207)
    picks = {'perp_plus17_track_choice': rg['closure:perp'][0] + 17,
             'trans_random': rnd.randrange(*rg['closure:trans']),
             'pole_random': rnd.randrange(*rg['closure:pole']),
             'eigP_random': rnd.randrange(*rg['closure:eigP'])}
    own = {}
    for k, idx in picks.items():
        S2 = set(S)
        S2.discard(frozenset(cl[idx]))
        r = invariant(S2, vm, inv)
        own[k] = {'clause': [(1 if l > 0 else -1, vm[abs(l)]) for l in cl[idx]], 'generators_preserving': sum(r),
                  'of': len(r), 'invariant': all(r)}
        print(k, own[k], flush=True)
    out['own_invariance_after_deletion'] = own
    lexres = {}
    lexres['unmodified'] = run_lex(SRC + '_copy') if False else None
    # unmodified copy (lex_premise writes NAME.lexpremise.json, so run it on a copy in our folder)
    name = os.path.join(U.TMP, 'C_unmodified')
    write_variant(name, cl, secs, nv)
    lexres['unmodified'] = run_lex(name)
    print('unmodified', lexres['unmodified'], flush=True)
    for k in ('trans_random', 'pole_random', 'perp_plus17_track_choice'):
        idx = picks[k]
        sec_of = [s for s, (a, b) in rg.items() if a <= idx < b][0]
        new = cl[:idx] + cl[idx + 1:]
        secs2 = [[s, n - 1 if s == sec_of else n] for s, n in secs]
        name = os.path.join(U.TMP, 'C_drop_' + k)
        write_variant(name, new, secs2, nv)
        lexres['drop_' + k] = run_lex(name)
        print(k, lexres['drop_' + k], flush=True)
    # forged lazy clause (3 edges in 3 different setting pairs; no cores in the state, so it is no core image)
    forged = [-inv[('e', (0, 0), (1, 0))], -inv[('e', (1, 1), (2, 0))], -inv[('e', (2, 1), (3, 0))]]
    new = [list(c) for c in cl] + [forged]
    secs2 = [[s, n + 1 if s == 'lazy' else n] for s, n in secs]
    name = os.path.join(U.TMP, 'C_forged_lazy')
    write_variant(name, new, secs2, nv)
    lexres['forged_lazy_3edge'] = run_lex(name)
    print('forged', lexres['forged_lazy_3edge'], flush=True)
    out['lex_premise_runs'] = lexres
    json.dump(out, open(os.path.join(U.OUT, 'c_lex_controls.json'), 'w'), indent=1, default=str)
    for f in os.listdir(U.TMP):
        if f.startswith('C_') and f.endswith('.cnf.gz'):
            os.remove(os.path.join(U.TMP, f))
    print('done')


if __name__ == '__main__':
    main()
