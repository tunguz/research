#!/usr/bin/env python3
"""C6 (round 2): how much do B1's and B2's blocked sets overlap?  (independence assessment)

Reads both archived CNFs, takes the non-prefix (blocking) clauses as edge sets, and reports the size
of the intersection, which B2 cores have their whole orbit inside B1's blocked union, which B1 orbit
they coincide with, and the certificate method of the matching B1 set.  Also: is any B2 core a
superset of (i.e. implied by) a B1-blocked set, and vice versa (subsumption between blocking clauses).
"""
import gzip
import itertools
import json
import os

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
B1CNF = os.path.join(ROOT, 'attack/exact/certify/sat_proof/P4B11_exact.cnf.gz')
B2CNF = os.path.join(ROOT, 'attack/exact/cegar4x11/proof/P4B11_B2.cnf.gz')
ARCH = os.path.join(ROOT, 'nonmax/results/cegar_P4B11_state.json')
X4 = os.path.join(ROOT, 'attack/exact/certify/exact_cegar_X4_state.json')
B2STATE = os.path.join(ROOT, 'attack/exact/cegar4x11/state_fresh.json')
B1SUM = os.path.join(ROOT, 'attack/exact/certify/summary.json')
NPREFIX = 16362 + 1145


def read_rest(path):
    out = []
    cur = []
    n = 0
    with gzip.open(path, 'rt') as f:
        for line in f:
            if line[0] in 'cp':
                continue
            for t in line.split():
                v = int(t)
                if v == 0:
                    if n >= NPREFIX:
                        out.append(frozenset(cur))
                    n += 1
                    cur = []
                else:
                    cur.append(v)
    return out


def orbit(core, P=4):
    out = set()
    perms = list(itertools.permutations(range(3)))
    for sp in itertools.permutations(range(P)):
        for ops in itertools.product(perms, repeat=P):
            img = set()
            for (x, i), (y, j) in core:
                a = (sp[x], ops[x][i]); b = (sp[y], ops[y][j])
                img.add((a, b) if a < b else (b, a))
            out.add(frozenset(img))
    return out


def main():
    r1 = set(read_rest(B1CNF))
    r2 = set(read_rest(B2CNF))
    res = {'b1_blocked': len(r1), 'b2_blocked': len(r2), 'intersection': len(r1 & r2)}
    arch = json.load(open(ARCH))['cores']
    x4 = json.load(open(X4))['cores']
    b2 = json.load(open(B2STATE))['cores']
    meth = {r['core']: r['method'] for r in json.load(open(B1SUM))['P4']['rows']}
    b1sets = {f'P4_{k}': orbit([tuple(map(tuple, e)) for e in arch[k]]) for k in range(len(arch)) if meth[k] != '-'}
    b1sets.update({f'X4_{k}': orbit([tuple(map(tuple, e)) for e in x4[k]]) for k in range(len(x4))})
    b1meth = {t: (meth[int(t[3:])] if t.startswith('P4') else ['algebraic', 'combinatorial'][int(t[3:])]) for t in b1sets}
    rows = []
    for k, C in enumerate(b2):
        o = orbit([tuple(map(tuple, e)) for e in C])
        same = [(t, b1meth[t]) for t, ob in b1sets.items() if ob == o]
        # does some B1 orbit element sit inside a B2 core (B1 block subsumes B2 block)?
        Cs = frozenset((tuple(u), tuple(v)) if tuple(u) < tuple(v) else (tuple(v), tuple(u)) for u, v in C)
        sub_by_b1 = sorted({t for t, ob in b1sets.items() if any(s <= Cs for s in ob)})
        rows.append({'b2_core': k, 'edges': len(C), 'orbit': len(o), 'same_orbit_as_b1': same,
                     'b1_set_inside_this_b2_core': sub_by_b1})
    res['rows'] = rows
    res['b2_cores_equal_to_a_b1_orbit'] = sum(1 for r in rows if r['same_orbit_as_b1'])
    res['b2_cores_subsumed_by_a_b1_block'] = sum(1 for r in rows if r['b1_set_inside_this_b2_core'])
    print(json.dumps(res, indent=1))
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'r2_overlap.json'), 'w') as f:
        json.dump(res, f, indent=1)


if __name__ == '__main__':
    main()
