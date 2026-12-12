#!/usr/bin/env python3
"""Negative controls for rupcheck on B1's instance (written for C6).

Writes, into OUTDIR:
  base_only.cnf          : B1's CNF with every all-negative edge clause beyond the base model removed
                           (i.e. only graph_sat + symbreak clauses kept) -> B1's proof must fail.
  no_extra.cnf           : B1's CNF without the clauses that come ONLY from the 2 new sets' orbits
                           (tests whether the proof needs them; informative, not a pass/fail control).
  mut_K.drat (several)   : B1's proof with one literal of lemma K negated -> expected to fail at K
                           (a mutated clause can still be RUP by chance; reported as observed).
usage: make_controls.py B1_CNF_PLAIN B1_DRAT_PLAIN CNF_COMPARE_JSON OUTDIR
"""
import itertools
import json
import os
import random
import sys

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'


def main():
    cnf_fn, drat_fn, cmp_fn, outdir = sys.argv[1:5]
    os.makedirs(outdir, exist_ok=True)
    sys.path.insert(0, ROOT + '/nonmax')
    import graph_sat as GS
    import symbreak
    from cegar import canon
    cnf, pool, V, cross = GS.build(4, 11, None, True, False)

    def ev(u, v):
        u, v = canon((u, v))
        return pool.id(('e', u, v))
    base = {tuple(sorted(set(c))) for c in cnf.clauses} | {tuple(sorted(set(c))) for c in symbreak.clauses(4, ev, pool)}
    lines = open(cnf_fn).read().split('\n')
    hdr = lines[0]
    cls = [l for l in lines[1:] if l.strip()]
    keep = [l for l in cls if tuple(sorted(set(int(t) for t in l.split()[:-1]))) in base]
    with open(os.path.join(outdir, 'base_only.cnf'), 'w') as f:
        f.write('p cnf 5554 %d\n' % len(keep))
        f.write('\n'.join(keep) + '\n')
    # orbit of the 2 extra sets vs the rest
    P = 4
    Vv = [(x, i) for x in range(P) for i in range(3)]
    crs = [(u, v) for u, v in itertools.combinations(Vv, 2) if u[0] != v[0]]
    evar = {e: k + 1 for k, e in enumerate(crs)}
    perms3 = list(itertools.permutations(range(3)))
    group = [(f, pr) for f in itertools.permutations(range(P)) for pr in itertools.product(perms3, repeat=P)]

    def orbit(core):
        out = set()
        for f, pr in group:
            s = set()
            for a, b in core:
                u = (f[a[0]], pr[a[0]][a[1]]); v = (f[b[0]], pr[b[0]][b[1]])
                if u > v:
                    u, v = v, u
                s.add(-evar[(u, v)])
            out.add(tuple(sorted(s)))
        return out
    info = json.load(open(ROOT + '/attack/exact/certify/sat_proof/P4B11_exact.json'))
    arch = json.load(open(ROOT + '/nonmax/results/cegar_P4B11_state.json'))['cores']
    extra = json.load(open(ROOT + '/attack/exact/certify/exact_cegar_X4_state.json'))['cores']
    o_arch = set()
    for k in info['blocked_saved_cores']:
        o_arch |= orbit(arch[k])
    o_extra = set()
    for C in extra:
        o_extra |= orbit(C)
    only_extra = o_extra - o_arch
    keep2 = [l for l in cls if tuple(sorted(set(int(t) for t in l.split()[:-1]))) not in only_extra]
    with open(os.path.join(outdir, 'no_extra.cnf'), 'w') as f:
        f.write('p cnf 5554 %d\n' % len(keep2))
        f.write('\n'.join(keep2) + '\n')
    # mutations
    plines = open(drat_fn).read().split('\n')
    lem_pos = [i for i, l in enumerate(plines) if l.strip() and not l.startswith('d')]
    rng = random.Random(20261206)
    picks = sorted(rng.sample(range(1, 221700), 6)) + [221704]
    muts = []
    for K in picks:
        i = lem_pos[K - 1]
        toks = plines[i].split()
        lits = [int(t) for t in toks[:-1]]
        j = rng.randrange(len(lits))
        lits2 = list(lits); lits2[j] = -lits2[j]
        pl = list(plines); pl[i] = ' '.join(map(str, lits2)) + ' 0'
        with open(os.path.join(outdir, f'mut_{K}.drat'), 'w') as f:
            f.write('\n'.join(pl))
        muts.append({'lemma': K, 'orig': lits, 'mutated': lits2})
    summ = {'base_only_clauses': len(keep), 'no_extra_clauses': len(keep2), 'only_extra_orbit_clauses': len(only_extra),
            'mutations': muts}
    json.dump(summ, open(os.path.join(outdir, 'controls.json'), 'w'), indent=1)
    print(json.dumps(summ)[:2000])


if __name__ == '__main__':
    main()
