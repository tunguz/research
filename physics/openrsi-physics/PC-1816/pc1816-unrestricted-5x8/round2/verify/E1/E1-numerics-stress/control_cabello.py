"""Positive control for the independent machinery (indep.Geo oracle + closed-set
enumeration): Cabello's five Alice bases at G = I.  Expected: every word
excludable and minimum number of Bob settings (arbitrary POVMs) = 9.
Top-down enumeration of closed sets: infeasible closed sets are expanded,
feasible ones recorded; the maximal feasible sets are the columns of an exact
ILP (HiGHS) and an LP.  Numerical."""
import json
import sys
import time

import numpy as np
from scipy.optimize import LinearConstraint, milp, linprog

import indep

if __name__ == '__main__':
    t0 = time.time()
    w = np.exp(2j * np.pi / 3)
    F = [np.array([1, w, w * w]), np.array([1, 1, 1]), np.array([w * w, w, 1])]

    def flip(v, k):
        v = v.copy(); v[k] = -v[k]; return v
    alice = [list(np.eye(3, dtype=complex)), F, [flip(c, 2) for c in F], [flip(c, 1) for c in F], [flip(c, 0) for c in F]]
    geo = indep.Geo(alice)
    nb = geo.nb
    print('Cabello: words %d lines %d planes %d' % (nb, geo.nl, len(geo.planes)), flush=True)
    sing = sum(1 for x in range(nb) if geo.decide(geo.E_of(1 << x))[0] is not True)
    print('words not excludable at G=I:', sing, flush=True)
    ALL = (1 << nb) - 1
    seen = {ALL}
    stack = [ALL]
    feas = []
    nsdp = 0
    und = 0
    while stack:
        T = stack.pop()
        E = geo.E_of(T)
        v, val, info = geo.decide(E)
        nsdp += 1
        if v is None:
            und += 1
        if v is True or v is None:
            feas.append(T)
            continue
        for m in geo.masks:
            T2 = T & m
            if T2 != T and T2 and T2 not in seen:
                seen.add(T2)
                stack.append(T2)
    # maximal feasible
    feas = sorted(set(feas), key=lambda m: -m.bit_count())
    mx = []
    for m in feas:
        if not any((m | o) == o for o in mx):
            mx.append(m)
    print('closed sets visited %d, SDPs %d, undecided %d, feasible recorded %d, maximal %d, max size %d  %.0fs' % (
        len(seen), nsdp, und, len(feas), len(mx), mx[0].bit_count(), time.time() - t0), flush=True)
    A = np.zeros((nb, len(mx)))
    for j, m in enumerate(mx):
        for i in indep.bits(m):
            A[i, j] = 1
    lp = linprog(np.ones(len(mx)), A_ub=-A, b_ub=-np.ones(nb), bounds=(0, None), method='highs')
    r = milp(np.ones(len(mx)), constraints=LinearConstraint(A, lb=np.ones(nb)), integrality=np.ones(len(mx)),
             bounds=(0, 1), options={'time_limit': 300})
    print('fractional cover %.6f; integer cover %s (status %s)  %.0fs' % (lp.fun, r.fun, r.status, time.time() - t0), flush=True)
    json.dump({'config': 'Cabello 5 bases', 'words': nb, 'not_excludable': sing, 'closed_visited': len(seen), 'sdps': nsdp,
               'undecided': und, 'maximal_feasible': len(mx), 'max_size': mx[0].bit_count(),
               'fractional_cover': lp.fun, 'integer_cover': r.fun, 'milp_status': int(r.status), 'time_s': time.time() - t0},
              open('control_cabello.json', 'w'), indent=1)
