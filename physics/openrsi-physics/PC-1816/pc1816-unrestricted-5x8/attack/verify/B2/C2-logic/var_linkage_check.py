#!/usr/bin/env python3
"""C2 adversarial check: are the variables of the image (core-blocking) clauses and the lex clauses
in the audited CNF the *model's* edge variables (allocated by graph_sat.build and used by its base
clauses), rather than fresh variables silently allocated by IDPool.id() during CNF writing/auditing?

usage: var_linkage_check.py STATE_JSON CNF_GZ
"""
import gzip
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'nonmax'))


def main():
    st = json.load(open(sys.argv[1]))
    import graph_sat as GS
    cnf, ids, V, cross = GS.build(st['P'], st['B'], None, True, False)
    top_after_build = ids.top
    pool = dict(ids.obj2id)
    edge_keys = {k: v for k, v in pool.items() if isinstance(k, tuple) and k and k[0] == 'e'}
    cross_in_pool = all(('e', u, v) in pool for u, v in cross)
    edge_vars = set(edge_keys.values())
    base_vars = {abs(l) for c in cnf.clauses for l in c}
    nb = len(cnf.clauses)
    with gzip.open(sys.argv[2], 'rt') as f:
        cls = [[int(x) for x in l.split()[:-1]] for l in f if l[0] not in 'cp']
    rest = cls[nb:]
    lex = [c for c in rest if not all(l < 0 and -l in edge_vars for l in c)]
    img = [c for c in rest if all(l < 0 and -l in edge_vars for l in c)]
    img_vars = {abs(l) for c in img for l in c}
    lex_vars = {abs(l) for c in lex for l in c}
    out = {'pool_top_after_build': top_after_build, 'edge_keys_in_pool': len(edge_keys), 'cross_pairs': len(cross),
           'all_cross_pairs_in_pool_before_any_ev_call': cross_in_pool,
           'base_clauses': nb, 'base_max_var': max(base_vars), 'cnf_max_var': max(abs(l) for c in cls for l in c),
           'nonbase_clauses': len(rest), 'image_like_clauses': len(img), 'other_nonbase_clauses(lex)': len(lex),
           'image_vars_subset_of_edge_vars_used_in_base': img_vars <= (edge_vars & base_vars),
           'lex_vars_in_base': len(lex_vars & base_vars), 'lex_vars_not_in_base(aux)': len(lex_vars - base_vars),
           'lex_aux_vars_above_build_top': all(v > top_after_build for v in lex_vars - base_vars),
           'edge_vars_used_in_base': len(edge_vars & base_vars)}
    print(json.dumps(out))


if __name__ == '__main__':
    main()
