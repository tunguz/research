#!/usr/bin/env python3
"""Step 4: consistency and non-vacuity controls for the step-2 pricing.
 (i)  complementary slackness: each of the 12 cover columns should carry
      mu(col) = 18/18 exactly and the 30 support words should be covered once;
 (ii) negative controls: perturb mu (add +1/18 to one support word inside a
      cover column, or scale) -> the same DFS must report a feasible heavy set;
 (iii) a heavy set reported in (ii) is re-checked with the primal decomposition
      (explicit cone decomposition with residual) to confirm it is feasible.
Label: numerical."""
import json, sys, time, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c3lib as L


def dfs(g, num, cache, thresh):
    words = sorted(num, key=lambda i: (-num[i], i))
    viol = []

    def infeasible(E):
        if E in cache:
            return cache[E]
        if E == 0:
            cache[E] = True
            return True
        d, th = g.separator(E)
        res = False
        if d is not None and d > 1e-7:
            ok, marg, info = g.verify_separator(E, th)
            res = bool(ok)
        cache[E] = res
        return res

    def rec(start, T, n, E):
        for q in range(start, len(words)):
            w = words[q]
            if num[w] == 0:
                continue
            E2 = E & g.gen_of_word[w]
            if infeasible(E2):
                continue
            n2 = n + num[w]
            T2 = T + [w]
            if n2 >= thresh:
                viol.append((T2, n2, E2))
                if len(viol) >= 5:
                    return True
                continue
            rest = sum(num[w2] for w2 in words[q + 1:] if E2 & g.gen_of_word[w2])
            if n2 + rest >= thresh:
                if rec(q + 1, T2, n2, E2):
                    return True
        return False

    rec(0, [], 0, (1 << g.ng) - 1)
    return viol


if __name__ == '__main__':
    t0 = time.time()
    g = L.Geometry()
    cert = json.load(open(os.path.join(L.FAM, 'data', 't1_exact_cert.json')))
    num = {int(k): int(v) for k, v in cert['mu_numerators_over_18'].items()}
    cg = json.load(open(os.path.join(L.FAM, 'data', 't1cg_mubF6_s5_000-001-002-004-010.json')))
    masks = [int(h, 16) for h in cg['int_cover_hex']]
    out = {}
    colw = [sum(num[w] for w in num if (x >> w) & 1) for x in masks]
    cov = {w: sum(1 for x in masks if (x >> w) & 1) for w in num}
    out['column_numerators'] = colw
    out['support_cover_multiplicity'] = sorted(set(cov.values()))
    print(json.dumps({'column_numerators': colw, 'multiplicities': out['support_cover_multiplicity']}), flush=True)
    cache = {}
    controls = []
    # (a) +1 on a support word inside column 2 that shares the column with other support words
    for k in (2, 11, 0):
        inside = [w for w in num if (masks[k] >> w) & 1]
        w0 = min(inside, key=lambda w: num[w])
        num2 = dict(num); num2[w0] += 1
        viol = dfs(g, num2, cache, 19)
        rec = {'control': 'mu[%d] += 1/18 (word in column %d, column has %d support words)' % (w0, k, len(inside)),
               'violations_found': len(viol)}
        if viol:
            T, n2, E = viol[0]
            dist, Ls, c, Ps, Xs = g.decomposition(E)
            rec.update({'first_heavy_set': T, 'numerator': n2, 'primal_distance_of_heavy_set': dist})
        controls.append(rec)
        print(json.dumps(rec), flush=True)
    # (b) uniform scaling 19/18 (any weight-18 singleton becomes heavy)
    num3 = {w: v * 19 for w, v in num.items()}
    viol = dfs(g, num3, cache, 18 * 18 + 1)
    rec = {'control': 'mu scaled by 19/18', 'violations_found': len(viol)}
    controls.append(rec)
    print(json.dumps(rec), flush=True)
    out['controls'] = controls
    out['time'] = round(time.time() - t0, 1)
    json.dump(out, open('step4_controls.json', 'w'), indent=1)
