#!/usr/bin/env python3
"""C2 side check: does symbreak.clauses (as called by final_check / cnf_audit) allocate any NEW
('e', u, v) edge keys in the IDPool (which would be free variables not tied to the model), or only
auxiliary variables?  usage: lex_pool_check.py"""
import json
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'nonmax'))
import graph_sat as GS
import symbreak
cnf, ids, V, cross = GS.build(4, 11, None, True, False)
before = dict(ids.obj2id)
calls = []
def ev(u, v):
    u, v = (tuple(u), tuple(v))
    u, v = (u, v) if u < v else (v, u)
    calls.append((u, v))
    return ids.id(('e', u, v))
lc = symbreak.clauses(4, ev, ids)
after = dict(ids.obj2id)
new = {k: v for k, v in after.items() if k not in before}
new_e = [k for k in new if isinstance(k, tuple) and k and k[0] == 'e']
crossset = {(u, v) if u < v else (v, u) for u, v in cross}
print(json.dumps({'lex_clauses': len(lc), 'new_pool_keys': len(new), 'new_edge_keys': len(new_e),
                  'distinct_ev_queries': len(set(calls)), 'ev_queries_all_cross_pairs': set(calls) <= crossset,
                  'new_key_kinds': sorted({str(k[0]) if isinstance(k, tuple) and k else type(k).__name__ for k in new})}))
