#!/usr/bin/env python3
"""Context check for C4 (not part of the claim itself): is each of the 20 'irredundant' cores also
necessary relative to ALL 25 cores?  For k in the 20-core subset, solve
    base + lex + (orbits of the other 24 cores)
using the archived full CNF proof/P4B11_B2.cnf.gz (whose image part was audited to be exactly the
union of the 25 orbits).  SAT -> core k is necessary even with all 25 available (model checked);
UNSAT -> the 20-core subset is a minimal (irredundant) subset but not the only one / k is replaceable.
Also re-checks that the 25-core formula minus the 5 dropped cores' orbits equals the minimal CNF.
"""
import gzip
import itertools
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import c4_check as C  # noqa: E402

B2 = C.B2
SUBSET = C.SUBSET


def main():
    from pysat.solvers import Solver
    import graph_sat as GS
    st = json.load(open(os.path.join(B2, 'state_fresh.json')))
    P = st['P']
    cores = [[(tuple(u), tuple(v)) for u, v in Cc] for Cc in st['cores']]
    cnf, ids, V, cross = GS.build(P, st['B'], None, True, False)

    def ev(u, v):
        if u > v:
            u, v = v, u
        return ids.id(('e', u, v))

    orbits = {k: {frozenset(-ev(u, v) for u, v in img) for img in C.my_orbit(cores[k], P)} for k in range(len(cores))}
    hdr, full = C.read_cnf(os.path.join(B2, 'proof', 'P4B11_B2.cnf.gz'))
    nbl = 16362 + 1145
    head, rest = full[:nbl], full[nbl:]
    restsets = [frozenset(c) for c in rest]
    union25 = set().union(*orbits.values())
    out = {'full_header': hdr, 'full_clauses': len(full), 'full_rest_equals_union25': set(restsets) == union25}
    hdr_m, mini = C.read_cnf(os.path.join(B2, 'proof', 'P4B11_B2_minimal.cnf.gz'))
    out['full_head_equals_minimal_head'] = head == mini[:nbl]
    dropped = set().union(*(orbits[k] for k in range(len(cores)) if k not in SUBSET))
    out['full_minus_dropped_equals_minimal_rest'] = ({s for s in restsets if s not in dropped}
                                                     == {frozenset(c) for c in mini[nbl:]})
    res = {}
    for k in SUBSET:
        f = head + [c for c, s in zip(rest, restsets) if s not in orbits[k]]
        t0 = time.time()
        with Solver(name='glucose4', bootstrap_with=f) as s:
            ok = s.solve()
            m = s.get_model() if ok else None
        r = {'result': 'SAT' if ok else 'UNSAT', 'seconds': round(time.time() - t0, 2)}
        if ok:
            r['model_violations'] = C.check_model(m, f)
        res[k] = r
        print(k, r, flush=True)
    out['drop_one_from_25'] = res
    out['necessary_wrt_all_25'] = [k for k in SUBSET if res[k]['result'] == 'SAT']
    out['replaceable_wrt_all_25'] = [k for k in SUBSET if res[k]['result'] == 'UNSAT']
    json.dump(out, open(os.path.join(HERE, 'c4_context25.json'), 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'drop_one_from_25'}), flush=True)


if __name__ == '__main__':
    main()
