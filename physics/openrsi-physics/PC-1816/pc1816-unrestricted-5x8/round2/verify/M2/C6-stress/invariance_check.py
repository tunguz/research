#!/usr/bin/env python3
"""Exact syntactic check (verifier C6-stress): the coincident-ray base CNF for P=5, B=8 (track M2,
cmodel.build(5, 8, coinc=True, tri_extra=True, general_t3=True), imported read-only) is invariant
under every generator of the full relabelling group S_3 wr S_5 (outcome transpositions within a
setting and adjacent setting swaps), acting on the semantic variable names.  Cardinality clauses
(unnamed auxiliaries) are excluded; instead the set of Bob-group variables they count is checked
to be invariant.  Also checks that the stabilizer generators used for the branch fix the pair
{(0,0),(1,0)} and that they generate a group of the expected order |S_2 wr S_2| * |S_3 wr S_3|."""
import itertools
import json
import os
import sys

M2 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
sys.path.insert(0, M2)
import cmodel as M  # noqa: E402


def vk(u, v):
    return (u, v) if u < v else (v, u)


def make_map(P, sig, pis):
    def m(w):
        return (sig[w[0]], pis[w[0]][w[1]])
    return m


def map_key(key, m, P, sig, pis):
    t = key[0]
    if t in ('e', 'c', 's'):
        return (t,) + vk(m(key[1]), m(key[2]))
    if t == 'sz':
        return ('sz', m(key[1]), m(key[2]), m(key[3]))
    if t in ('g1', 'srv', 'gd'):
        return (t, m(key[1]))
    if t == 'g2':
        return ('g2',) + vk(m(key[1]), m(key[2]))
    if t == 'g3':
        return ('g3',) + tuple(sorted(m(w) for w in key[1:]))
    if t == 'zz':
        return ('zz', m(key[1]), m(key[2]))
    if t in ('cw', 'dw'):
        word = key[1]
        nw = [None] * P
        for x in range(P):
            nw[sig[x]] = pis[x][word[x]]
        nw = tuple(nw)
        if t == 'cw':
            return ('cw', nw, m(key[2]))
        return ('dw', nw, tuple(sorted(m(w) for w in key[2])))
    raise KeyError(key)


def gens_full(P):
    out = []
    ident = list(range(P))
    idp = [(0, 1, 2)] * P
    for x in range(P):
        for i in range(2):
            pis = list(idp)
            p = [0, 1, 2]
            p[i], p[i + 1] = p[i + 1], p[i]
            pis[x] = tuple(p)
            out.append((f'tau{x}_{i}', ident, pis))
    for x in range(P - 1):
        sig = list(ident)
        sig[x], sig[x + 1] = sig[x + 1], sig[x]
        out.append((f'swap{x}', sig, idp))
    return out


def main():
    P, B = 5, 8
    clauses, pool, info = M.build(P, B, coinc=True, tri_extra=True, general_t3=True)
    tags = info['tags']
    base = [cl for cl, tg in zip(clauses, tags) if tg != 'CARD']
    ncard = sum(1 for tg in tags if tg == 'CARD')
    keyed = []
    for cl in base:
        kc = []
        for l in cl:
            k = pool.obj(abs(l))
            assert k is not None, 'unnamed variable in a non-card clause'
            kc.append((k, l > 0))
        keyed.append(frozenset(kc))
    S = set(keyed)
    res = {'P': P, 'B': B, 'base_noncard_clauses': len(base), 'distinct': len(S), 'card_clauses': ncard,
           'generators': {}}
    groupkeys = {pool.obj(v) for v in info['allgroups']}
    for name, sig, pis in gens_full(P):
        m = make_map(P, sig, pis)
        bad = 0
        for kc in S:
            img = frozenset((map_key(k, m, P, sig, pis), s) for k, s in kc)
            if img not in S:
                bad += 1
        gimg = {map_key(k, m, P, sig, pis) for k in groupkeys}
        res['generators'][name] = {'clauses_not_mapped_into_set': bad, 'group_set_invariant': gimg == groupkeys}
        print(name, res['generators'][name], flush=True)
    # stabilizer generators of the branch (copied semantics from cegar_c2.stabilizer_generators)
    sys.path.insert(0, M2)
    import cegar_c2 as CG
    sg = CG.stabilizer_generators(P)
    V = [(x, i) for x in range(P) for i in range(3)]
    fix_ok = []
    perms = []
    for g in sg:
        mm = {w: g.get(w, w) for w in V}
        # must be a relabelling: setting-preserving bijection of vertices
        okb = sorted(mm.values()) == sorted(V)
        smap = {}
        for w in V:
            smap.setdefault(w[0], set()).add(mm[w][0])
        okr = all(len(s) == 1 for s in smap.values())
        fix = {mm[(0, 0)], mm[(1, 0)]} == {(0, 0), (1, 0)}
        fix_ok.append(okb and okr and fix)
        perms.append(tuple(V.index(mm[w]) for w in V))
    # group order by closure
    ident = tuple(range(len(V)))
    seen = {ident}
    frontier = [ident]
    while frontier:
        nf = []
        for h in frontier:
            for g in perms:
                c = tuple(g[h[k]] for k in range(len(V)))
                if c not in seen:
                    seen.add(c)
                    nf.append(c)
        frontier = nf
    res['stabilizer'] = {'n_generators': len(sg), 'each_fixes_pair_and_is_relabelling': all(fix_ok),
                         'generated_order': len(seen), 'expected_order': 8 * (6 ** 3 * 6)}
    print(res['stabilizer'], flush=True)
    res['all_invariant'] = all(v['clauses_not_mapped_into_set'] == 0 and v['group_set_invariant']
                               for v in res['generators'].values())
    json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'invariance_check.json'), 'w'), indent=1)
    print(json.dumps({'all_invariant': res['all_invariant']}))


if __name__ == '__main__':
    main()
