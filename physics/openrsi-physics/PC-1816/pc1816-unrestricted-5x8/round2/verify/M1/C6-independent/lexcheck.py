#!/usr/bin/env python3
"""Independent check of the lex-leader premises of a track CNF (verification of claim C6).

usage: lexcheck.py TRACK_PREFIX P OUTJSON
  1. the track varmap is injective (distinct ids have distinct semantic names);
  2. the lex clauses split into blocks (one per aux tag); each block is exactly the chain encoding of
     xs <=_lex ys:  [a0];  per position k either [-a_k, a_{k+1}] (x_k == y_k) or the three clauses
     [-a_k,-x,y], [-a_k,x,y,a_{k+1}], [-a_k,-x,-y,a_{k+1}]; it is checked that a_k := "prefix equal"
     satisfies the block whenever xs <=_lex ys (soundness direction), by the structure itself;
  3. all blocks use the same order xs = every edge variable exactly once (positive literals);
  4. in each block ys = sigma(xs) for a relabelling sigma (setting permutation + outcome permutations),
     found by search over the whole group;
  5. the independently generated semantic formula (gen.py, identical to the track CNF modulo lex and card,
     see compare.py) is invariant under every such sigma (clause set maps onto itself).
Then the lex-least edge assignment in every <sigma>-orbit of solutions satisfies all blocks, so adding the
lex block cannot turn a satisfiable formula unsatisfiable.
"""
import gzip
import itertools
import json
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen


def tup(x):
    return tuple(tup(y) for y in x) if isinstance(x, list) else x


def group(P):
    for sp in itertools.permutations(range(P)):
        for pis in itertools.product(itertools.permutations(range(3)), repeat=P):
            yield sp, pis


def vmap(sp, pis):
    return lambda w: (sp[w[0]], pis[w[0]][w[1]])


def map_name(n, f, P):
    k = n[0]
    if k == 'e':
        u, v = sorted((f(n[1]), f(n[2])))
        return ('e', u, v)
    if k == 'g1':
        return ('g1', f(n[1]))
    if k == 'g2':
        u, v = sorted((f(n[1]), f(n[2])))
        return ('g2', u, v)
    if k == 'g3':
        return ('g3',) + tuple(sorted(f(w) for w in n[1:]))
    if k == 's':
        return ('s', f(n[1]))
    if k in ('c', 'd'):
        t = n[1]
        img = [None] * P
        for x in range(P):
            y, j = f((x, t[x]))
            img[y] = j
        t2 = tuple(img)
        if k == 'c':
            return ('c', t2, f(n[2]))
        return ('d', t2, tuple(sorted(f(w) for w in n[2])))
    if k == 'R':
        a, b = sorted((f(n[1]), f(n[2])))
        return ('R', a, b, n[3])
    if k == 'P':
        a, b, kk = f(n[1]), f(n[2]), n[3]
        if b < a:
            a, b, kk = b, a, -kk
        return ('P', a, b, kk)
    if k == 'E':
        return ('E', f(n[1]))
    if k == 'I':
        a, b = sorted((f(n[1]), f(n[2])))
        return ('I', a, b)
    if k == 'H':
        a, m, b, c, j = f(n[1]), n[2], f(n[3]), f(n[4]), n[5]
        if c < b:
            b, c, m, j = c, b, m + j, -j
        return ('H', a, m, b, c, j)
    raise ValueError(n)


def main():
    pre, P, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    vm = json.load(gzip.open(pre + '.varmap.json.gz', 'rt'))
    name = {int(k): tup(v) for k, v in vm.items()}
    res = {'track_prefix': pre, 'P': P}
    res['varmap_injective'] = len(set(name.values())) == len(name)
    blocks = {}
    with gzip.open(pre + '.cnf.gz', 'rt') as f:
        for line in f:
            if line[0] in 'cp':
                continue
            lits = [int(t) for t in line.split()[:-1]]
            tags = [name[abs(l)][0] for l in lits if abs(l) in name and isinstance(name[abs(l)][0], tuple)]
            if tags:
                tg = tags[0]
                assert all(t == tg for t in tags), 'mixed lex tags in one clause'
                blocks.setdefault(tg, []).append(lits)
    res['lex_blocks'] = len(blocks)
    E = [n for n in name.values() if n[0] == 'e']
    ok_struct, orders, sigmas = True, set(), []
    for tg, cls in sorted(blocks.items()):
        aux = {}
        for c in cls:
            for l in c:
                n = name.get(abs(l))
                if n is not None and isinstance(n[0], tuple):
                    aux[n[1]] = abs(l)
        nk = max(aux)                       # a_0 .. a_nk
        A = [aux[k] for k in range(nk + 1)]
        sset = set(frozenset(c) for c in cls)
        assert len(sset) == len(cls)
        expect = {frozenset([A[0]])}
        xs, ys = [], []
        rest = set(sset) - expect
        if frozenset([A[0]]) not in sset:
            ok_struct = False
        for k in range(nk):
            simple = frozenset([-A[k], A[k + 1]])
            if simple in rest:
                rest.discard(simple)
                xs.append(None)
                ys.append(None)
                continue
            # find [-a_k, -x, y]
            tri = [c for c in rest if -A[k] in c and len(c) == 3 and all(abs(l) not in A for l in c if l != -A[k])]
            if len(tri) != 1:
                ok_struct = False
                break
            c3 = tri[0]
            others = [l for l in c3 if l != -A[k]]
            xneg = [l for l in others if l < 0]
            ypos = [l for l in others if l > 0]
            if len(xneg) != 1 or len(ypos) != 1:
                ok_struct = False
                break
            x, y = -xneg[0], ypos[0]
            need = [c3, frozenset([-A[k], x, y, A[k + 1]]), frozenset([-A[k], -x, -y, A[k + 1]])]
            if not all(c in rest for c in need):
                ok_struct = False
                break
            for c in need:
                rest.discard(c)
            xs.append(x)
            ys.append(y)
        if rest:
            ok_struct = False
        orders.add(tuple(x for x in xs))
        sigmas.append((tg, xs, ys))
    res['lex_structure_ok'] = ok_struct
    # fixed order: positions where x == y are recorded as None; reconstruct order using sigma later
    # find sigma for each block: ys[k] = sigma(xs[k]); None positions must be sigma-fixed edges
    found = []
    allE = sorted(E)
    for tg, xs, ys in sigmas:
        hit = None
        for sp, pis in group(P):
            f = vmap(sp, pis)
            good = True
            for x, y in zip(xs, ys):
                if x is None:
                    continue
                if map_name(name[x], f, P) != name[y]:
                    good = False
                    break
            if not good:
                continue
            # positions with x == y must be fixed edges, and the order of all positions must be one fixed
            # list of all edge variables: rebuild the full order by filling None with sigma-fixed edges
            fixed = [n for n in allE if map_name(n, f, P) == n]
            if sum(1 for x in xs if x is None) != len(fixed):
                good = False
            if good:
                hit = (sp, pis)
                break
        found.append({'tag': list(tg), 'sigma_settings': list(hit[0]) if hit else None,
                      'sigma_outcomes': [list(p) for p in hit[1]] if hit else None,
                      'positions': len(xs), 'moved': sum(1 for x in xs if x is not None)})
    res['blocks'] = found
    res['all_blocks_are_relabellings'] = all(b['sigma_settings'] is not None for b in found)
    # check the fixed order: non-None xs across blocks consistent with one global list containing every
    # edge variable once.  Each block's xs (non-None) must be a subsequence of a common order; we check that
    # the relative order of any two edge variables is the same in all blocks where both appear.
    pos = {}
    consistent = True
    for tg, xs, ys in sigmas:
        seq = [x for x in xs if x is not None]
        if len(set(seq)) != len(seq):
            consistent = False
        for idx, x in enumerate(xs):
            if x is None:
                continue
            if x in pos and pos[x] != idx:
                consistent = False
            pos[x] = idx
    res['common_position_of_each_edge_variable'] = consistent
    res['edge_vars_in_lex'] = len(pos)
    res['edge_vars_total'] = len(E)
    res['every_block_length_equals_edge_count'] = all(b['positions'] == len(E) for b in found)
    # positions: an edge with None in some block must still be at a fixed index; since all blocks have
    # length = #edges and every moved edge has one common index, the fixed edges fill the remaining
    # indices; we check that for each block the None indices are exactly the indices of its fixed edges
    # (indices known from other blocks where these edges move).
    idx_of = {name[x]: i for x, i in pos.items()}
    fill_ok = True
    for (tg, xs, ys), b in zip(sigmas, found):
        if b['sigma_settings'] is None:
            fill_ok = False
            continue
        f = vmap(b['sigma_settings'], [tuple(p) for p in b['sigma_outcomes']])
        for n in allE:
            if map_name(n, f, P) == n:
                i = idx_of.get(n)
                if i is None or xs[i] is not None:
                    fill_ok = False
    res['fixed_edges_at_their_common_index'] = fill_ok
    # 5. invariance of the semantic formula under each sigma
    pool, sec = gen.build(P, None)
    S = set()
    for s, cls in sec.items():
        for c in cls:
            S.add(frozenset((l > 0, pool.names[abs(l) - 1]) for l in c))
    inv = []
    for b in found:
        if b['sigma_settings'] is None:
            inv.append(False)
            continue
        f = vmap(b['sigma_settings'], [tuple(p) for p in b['sigma_outcomes']])
        bad = 0
        for c in S:
            img = frozenset((sg, map_name(n, f, P)) for sg, n in c)
            if img not in S:
                bad += 1
        inv.append(bad == 0)
    res['semantic_formula_invariant_under_each_sigma'] = inv
    res['semantic_clauses'] = len(S)
    res['all_ok'] = (res['varmap_injective'] and ok_struct and res['all_blocks_are_relabellings'] and consistent
                     and res['every_block_length_equals_edge_count'] and fill_ok and all(inv)
                     and len(pos) == len(E))
    json.dump(res, open(out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != 'blocks'}, indent=1))
    for b in found:
        print(b)


if __name__ == '__main__':
    main()
