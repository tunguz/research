#!/usr/bin/env python3
"""Exact (sympy) witnesses for the complex seeds whose polygon P(O) is nonempty but
has empty interior (LP margin exactly 0), so that the 'nonempty' decision there does
not rest on floating point.  Forced equalities come from columns with zero entries;
they are solved exactly, the remaining free parameter is chosen numerically and
rationalised, and every constraint is then checked exactly."""
import json
import os

import numpy as np
import sympy as sp
from scipy.optimize import minimize_scalar

OUT = os.path.dirname(os.path.abspath(__file__))


def main():
    d = json.load(open(os.path.join(OUT, 'c2_complex_results.json')))
    res = {}
    x1, x2, x3, t = sp.symbols('x1 x2 x3 t', real=True)
    X = [x1, x2, x3]
    for fam in d:
        for r in d[fam]['records']:
            if not (r['fm_status'] == 'nonempty' and abs(r['lp_margin_t']) <= 1e-9):
                continue
            N = r['N']
            cols = [[sp.sqrt(N[l][j]) for l in range(3)] for j in range(3)]
            cons = []
            for o in cols:
                for k in range(3):
                    cons.append(o[k] * X[k] - sum(o[l] * X[l] for l in range(3) if l != k))
            eqs = [x1 + x2 + x3 - 1]
            for o in cols:
                z = [l for l in range(3) if o[l] == 0]
                nz = [l for l in range(3) if o[l] != 0]
                if len(z) == 2:
                    eqs.append(X[nz[0]])
                elif len(z) == 1:
                    i, j = nz
                    eqs.append(o[i] * X[i] - o[j] * X[j])
            sol = sp.solve(eqs, X, dict=True)
            assert len(sol) == 1
            sol = sol[0]
            free = [v for v in X if v not in sol]
            subs = dict(sol)
            if free:
                fv = free[0]
                exprs = [sp.lambdify(fv, c.subs(subs)) for c in cons] + \
                        [sp.lambdify(fv, -v.subs(subs) if v in subs else -v) for v in X]
                f = lambda s: max(float(e(s)) if not np.isscalar(e(s)) or True else 0 for e in exprs)
                best = minimize_scalar(f, bounds=(0, 1), method='bounded')
                val = sp.Rational(str(round(best.x, 8)))
                subs = {k: v.subs(fv, val) for k, v in subs.items()}
                subs[fv] = val
            xs = [sp.nsimplify(subs[v]) if not isinstance(subs[v], sp.Basic) else subs[v] for v in X]
            ok = True
            worst = []
            for c in cons:
                e = sp.simplify(c.subs(dict(zip(X, xs))))
                nonpos = (e == 0) or bool(e.is_nonpositive)
                worst.append(float(e))
                ok &= nonpos
            ok &= all(bool(sp.simplify(v).is_nonnegative) for v in xs)
            ok &= sp.simplify(sum(xs) - 1) == 0
            res[f'{fam}_{r["index"]}'] = {'N': N, 'witness': [str(v) for v in xs], 'exact_ok': bool(ok),
                                         'max_constraint_value': max(worst)}
            print(fam, r['index'], ok, [str(v) for v in xs], 'max cons %.3g' % max(worst), flush=True)
    json.dump(res, open(os.path.join(OUT, 'c2_complex_degenerate_witnesses.json'), 'w'), indent=1)
    print('all exact ok:', all(v['exact_ok'] for v in res.values()), 'n =', len(res))


if __name__ == '__main__':
    main()
