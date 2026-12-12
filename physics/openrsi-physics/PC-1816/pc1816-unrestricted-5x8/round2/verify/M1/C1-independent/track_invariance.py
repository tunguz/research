#!/usr/bin/env python3
"""Independent check (own code) that the track's proved CNF minus its lex section is invariant under
the 11 relabelling generators used by its lex-leader clauses, and that the lex section consists of
x <=_lex x o sigma chains for exactly those generators over the 54 (P=4) / 27 (P=3) edge variables.

Usage: track_invariance.py <cnf.gz> <varmap.json.gz> <sections.json> <P> <out.json>
"""
import gzip
import itertools
import json
import sys


def tup(x):
    if isinstance(x, list):
        return tuple(tup(y) for y in x)
    return x


def main():
    cnf_path, vm_path, sec_path, P, out = sys.argv[1:6]
    P = int(P)
    vm = {int(k): tup(v) for k, v in json.load(gzip.open(vm_path, 'rt')).items()}
    idof = {v: k for k, v in vm.items()}
    clauses = []
    with gzip.open(cnf_path, 'rt') as f:
        for line in f:
            if line.startswith(('c', 'p')):
                continue
            clauses.append([int(t) for t in line.split()][:-1])
    secs = json.load(open(sec_path))
    sec_of = []
    for name, cnt in secs:
        sec_of.extend([name] * cnt)
    assert len(sec_of) == len(clauses)
    nonlex = [c for c, s in zip(clauses, sec_of) if s != 'lex']
    lexcl = [c for c, s in zip(clauses, sec_of) if s == 'lex']
    cset = set(frozenset(c) for c in nonlex)

    gens = []
    for x in range(P):
        for i in range(2):
            gens.append({(x, i): (x, i + 1), (x, i + 1): (x, i)})
    for x in range(P - 1):
        m = {}
        for i in range(3):
            m[(x, i)] = (x + 1, i)
            m[(x + 1, i)] = (x, i)
        gens.append(m)

    def mapkey(m, key):
        s = lambda w: m.get(w, w)
        tag = key[0]
        if tag == 'e':
            a, b = sorted((s(key[1]), s(key[2])))
            return ('e', a, b)
        if tag in ('R', 'P'):
            a, b, k = s(key[1]), s(key[2]), key[3]
            if a > b:
                a, b = b, a
                if tag == 'P':
                    k = -k
            if tag == 'R' and k == 0 and a[0] != b[0]:
                return ('e', a, b)
            return (tag, a, b, k)
        if tag in ('E', 'g1', 's', 'sc'):
            return (tag, s(key[1]))
        if tag in ('I', 'g2'):
            a, b = sorted((s(key[1]), s(key[2])))
            return (tag, a, b)
        if tag == 'g3':
            return ('g3',) + tuple(sorted(s(w) for w in key[1:]))
        if tag == 'z':
            return ('z', s(key[1]), s(key[2]))
        if tag == 'H':
            a, mm, b, c, j = key[1:]
            a, b, c = s(a), s(b), s(c)
            if b > c:
                b, c, mm, j = c, b, mm + j, -j
            return ('H', a, mm, b, c, j)
        if tag in ('c', 'd'):
            t = key[1]
            word = [(x, t[x]) for x in range(P)]
            img = sorted(s(w) for w in word)
            t2 = tuple(w[1] for w in img)
            assert [w[0] for w in img] == list(range(P))
            if tag == 'c':
                return ('c', t2, s(key[2]))
            T = key[2]
            return ('d', t2, tuple(sorted(s(w) for w in T)))
        raise KeyError(key)

    res = {'cnf': cnf_path, 'nonlex_clauses': len(nonlex), 'lex_clauses': len(lexcl), 'generators': len(gens)}
    missing_keys = 0
    fails = []
    for gi, m in enumerate(gens):
        bad = 0
        for c in nonlex:
            img = []
            for l in c:
                k2 = mapkey(m, vm[abs(l)])
                if k2 not in idof:
                    missing_keys += 1
                    bad += 1
                    break
                img.append(idof[k2] if l > 0 else -idof[k2])
            else:
                if frozenset(img) not in cset:
                    bad += 1
        fails.append(bad)
        print('generator', gi, 'non-invariant clauses', bad, flush=True)
    res['noninvariant_per_generator'] = fails
    res['missing_image_keys'] = missing_keys
    # lex section: reconstruct expected chains
    V = [(x, i) for x in range(P) for i in range(3)]
    order = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    xs = [idof[('e', u, v)] for u, v in order]
    expected = []
    for k, m in enumerate(gens):
        s = lambda w: m.get(w, w)
        ys = [idof[('e',) + tuple(sorted((s(u), s(v))))] for u, v in order]
        a = [idof[(('lex', k), j)] for j in range(len(xs) + 1)]
        expected.append(frozenset([a[0]]))
        for j, (x, y) in enumerate(zip(xs, ys)):
            if x == y:
                expected.append(frozenset([-a[j], a[j + 1]]))
                continue
            expected.append(frozenset([-a[j], -x, y]))
            expected.append(frozenset([-a[j], x, y, a[j + 1]]))
            expected.append(frozenset([-a[j], -x, -y, a[j + 1]]))
    res['lex_section_equals_expected'] = (sorted(map(sorted, expected)) == sorted(map(sorted, map(frozenset, lexcl))))
    # lex aux variables must not occur outside the lex section
    lexvars = set(abs(l) for c in lexcl for l in c) - set(xs)
    res['lex_aux_used_outside_lex'] = sum(1 for c in nonlex if any(abs(l) in lexvars for l in c))
    json.dump(res, open(out, 'w'), indent=1)
    print(res)


if __name__ == '__main__':
    main()
