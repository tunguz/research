#!/usr/bin/env python3
"""C6 verifier: independent re-implementation of the invariance premise of lex-leader breaking.
Checks that the set of clauses of the proved CNF over semantic variables (base minus counter, plus
closure) is mapped onto itself by random elements of the full relabelling group (random setting
permutation and random outcome permutation in every setting), with my own group action, and that
the lex section only mentions edge variables and lex auxiliaries.  Also checks that the image of
every variable exists (no variable is left outside the orbit structure).
usage: indep_invariance.py NAME NSAMPLES SEED"""
import gzip
import itertools
import json
import random
import sys


def vt(x):
    return tuple(vt(y) for y in x) if isinstance(x, list) else x


def main():
    name, ns, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    secs = json.load(open(name + '.sections.json'))
    vm = {int(k): vt(v) for k, v in json.load(gzip.open(name + '.varmap.json.gz', 'rt')).items()}
    inv = {o: i for i, o in vm.items()}
    cls = []
    with gzip.open(name + '.cnf.gz', 'rt') as f:
        cur = []
        for line in f:
            if line[0] in 'cp':
                continue
            for t in line.split():
                x = int(t)
                if x == 0:
                    cls.append(tuple(cur))
                    cur = []
                else:
                    cur.append(x)
    bysec, pos = {}, 0
    for s, n in secs:
        bysec[s] = cls[pos:pos + n]
        pos += n
    SEMK = {'e', 'g1', 'g2', 'g3', 's', 'c', 'd', 'R', 'P', 'E', 'I', 'H'}
    sem = lambda v: v in vm and isinstance(vm[v][0], str) and vm[v][0] in SEMK
    base_sem = [c for c in bysec['base'] if all(sem(abs(l)) for l in c)]
    nonsem_base = len(bysec['base']) - len(base_sem)
    clos = [c for s, cl in bysec.items() if s.startswith('closure:') for c in cl]
    lex_kinds = set()
    for c in bysec.get('lex', []):
        for l in c:
            o = vm.get(abs(l))
            lex_kinds.add('noname' if o is None else (o[0] if isinstance(o[0], str) else 'aux:' + str(o[0][0])))
    P = 1 + max(o[1][0] for o in vm.values() if o[0] == 'E')
    S = {frozenset(c) for c in base_sem + clos}
    rng = random.Random(seed)
    results = []
    for t in range(ns):
        sig = list(range(P))
        rng.shuffle(sig)
        rho = []
        for x in range(P):
            p = [0, 1, 2]
            rng.shuffle(p)
            rho.append(p)
        V = lambda w: (sig[w[0]], rho[w[0]][w[1]])

        def img(o):
            k = o[0]
            if k in ('e', 'g2', 'I'):
                a, b = sorted((V(o[1]), V(o[2])))
                return (k, a, b)
            if k in ('g1', 's', 'E'):
                return (k, V(o[1]))
            if k == 'g3':
                return ('g3',) + tuple(sorted(V(w) for w in o[1:]))
            if k == 'c':
                word = [None] * P
                for x in range(P):
                    word[sig[x]] = rho[x][o[1][x]]
                return ('c', tuple(word), V(o[2]))
            if k == 'd':
                word = [None] * P
                for x in range(P):
                    word[sig[x]] = rho[x][o[1][x]]
                return ('d', tuple(word), tuple(sorted(V(w) for w in o[2])))
            if k == 'R':
                a, b = sorted((V(o[1]), V(o[2])))
                return ('R', a, b, o[3])
            if k == 'P':
                a, b, n = V(o[1]), V(o[2]), o[3]
                return ('P', a, b, n) if a < b else ('P', b, a, -n)
            if k == 'H':
                # semantics R(a,b,m) & R(a,c,m+j); canonical storage has b < c
                a, m, b, c, j = V(o[1]), o[2], V(o[3]), V(o[4]), o[5]
                return ('H', a, m, b, c, j) if b < c else ('H', a, m + j, c, b, -j)
            raise ValueError(o)
        missing = 0
        mp = {}
        for c in S:
            for l in c:
                v = abs(l)
                if v not in mp:
                    o2 = img(vm[v])
                    if o2 not in inv:
                        missing += 1
                        mp[v] = None
                    else:
                        mp[v] = inv[o2]
        if missing:
            results.append({'sample': t, 'missing_images': missing})
            continue
        S2 = {frozenset((mp[abs(l)] if l > 0 else -mp[abs(l)]) for l in c) for c in S}
        results.append({'sample': t, 'sig': sig, 'invariant': S2 == S})
    ok = all(r.get('invariant') for r in results)
    print(json.dumps({'cnf': name, 'P': P, 'semantic_clauses': len(S), 'base_nonsemantic_clauses': nonsem_base,
                      'lex_variable_kinds': sorted(lex_kinds), 'samples': ns, 'all_invariant': ok,
                      'non_invariant_samples': [r for r in results if not r.get('invariant')][:5]}))


if __name__ == '__main__':
    main()
