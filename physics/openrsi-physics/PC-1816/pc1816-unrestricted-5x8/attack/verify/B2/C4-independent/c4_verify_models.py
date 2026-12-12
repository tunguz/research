#!/usr/bin/env python3
"""Pure-Python re-verification of the saved irredundancy witnesses (no numpy, no solver).

For each dropped core k: the saved total assignment (true_vars; all other variables false) must
satisfy every clause of regen_minimal.cnf except images of core k, read directly from the DIMACS
file; the image clauses of core k are identified by recomputing core k's orbit from
state_fresh.json with a second, differently written orbit routine (generators closure / BFS).

usage: c4_verify_models.py irredundancy_<solver>.json
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
STATE = os.path.join(ROOT, 'attack', 'exact', 'cegar4x11', 'state_fresh.json')


def orbit_bfs(core, P=4):
    """closure of {core} under generators: outcome transpositions (x,0<->1), (x,1<->2) and setting transpositions."""
    gens = []
    for x in range(P):
        for i in range(2):
            gens.append({(x, i): (x, i + 1), (x, i + 1): (x, i)})
    for x in range(P - 1):
        gens.append({**{(x, i): (x + 1, i) for i in range(3)}, **{(x + 1, i): (x, i) for i in range(3)}})
    def norm(es):
        return frozenset(tuple(sorted(e)) for e in es)
    start = norm((tuple(u), tuple(v)) for u, v in core)
    seen = {start}
    stack = [start]
    while stack:
        cur = stack.pop()
        for g in gens:
            nxt = norm((g.get(u, u), g.get(v, v)) for u, v in cur)
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    return seen


def main():
    W = json.load(open(sys.argv[1]))
    st = json.load(open(STATE))
    # edge variable map: recompute from graph_sat's IDPool order would reuse code; instead read it from
    # the pickle written by c4_build (graph_sat ids) -- only the edge -> variable map is taken from there
    import pickle
    D = pickle.load(open(os.path.join(HERE, 'base_and_images.pkl'), 'rb'))
    evar = {eval(k): v for k, v in D['evar'].items()}     # key repr of (u, v)
    clauses = []
    with open(os.path.join(HERE, 'regen_minimal.cnf')) as f:
        for line in f:
            if line[0] in 'pc':
                continue
            lits = list(map(int, line.split()))
            clauses.append(tuple(sorted(lits[:-1])))
    res = []
    for rec in W['per_core']:
        k = rec['core']
        orb = orbit_bfs(st['cores'][k])
        imgcl = {tuple(sorted(-evar[e] for e in img)) for img in orb}
        T = set(rec['true_vars'])
        bad_other, viol_k, n_k = 0, 0, 0
        for c in clauses:
            ok = any((l > 0 and l in T) or (l < 0 and -l not in T) for l in c)
            if c in imgcl:
                n_k += 1
                viol_k += (not ok)
            elif not ok:
                bad_other += 1
        r = {'core': k, 'orbit_size_bfs': len(orb), 'image_clauses_found_in_file': n_k,
             'violated_other_clauses': bad_other, 'violated_images_of_k': viol_k,
             'witness_ok': bad_other == 0 and viol_k >= 1 and n_k == len(orb)}
        res.append(r)
        print(r, flush=True)
    out = {'source': os.path.basename(sys.argv[1]), 'results': res, 'all_ok': all(r['witness_ok'] for r in res)}
    with open(os.path.join(HERE, 'verify_models_' + os.path.basename(sys.argv[1])), 'w') as f:
        json.dump(out, f, indent=1)
    print('ALL_OK', out['all_ok'])


if __name__ == '__main__':
    main()
