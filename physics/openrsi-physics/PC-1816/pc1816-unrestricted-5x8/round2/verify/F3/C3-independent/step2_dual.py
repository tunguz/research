#!/usr/bin/env python3
"""Step 2 (lower bound): independent pricing of the track's dual mu at G = I.
mu (30 words, numerators over 18) is read from the track's data files (input).
DFS over subsets T of supp(mu) (words sorted by weight), maintaining the set
E(T) of generators valid for all of T.  A branch is pruned only when E(T) is
certified infeasible by a separator verified in numpy with positive margin
(c3lib.verify_separator); any uncertified verdict is treated as FEASIBLE
(conservative).  Goal: no feasible T with mu(T) > 1 (numerator >= 19).
Writes step2_dual.json and step2_dual.log.  Label: numerical."""
import json, sys, time, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c3lib as L

if __name__ == '__main__':
    solver = sys.argv[1] if len(sys.argv) > 1 else 'CLARABEL'
    t0 = time.time()
    g = L.Geometry()
    cert = json.load(open(os.path.join(L.FAM, 'data', 't1_exact_cert.json')))
    num = {int(k): int(v) for k, v in cert['mu_numerators_over_18'].items()}
    cg = json.load(open(os.path.join(L.FAM, 'data', 't1cg_mubF6_s5_000-001-002-004-010.json')))
    mu_f = np.array(cg['best_mu'])
    supp_f = sorted(int(i) for i in np.where(mu_f > 1e-9)[0])
    agree = (supp_f == sorted(num)) and max(abs(mu_f[i] - num[i] / 18) for i in num) < 1e-9
    total = sum(num.values())
    words = sorted(num, key=lambda i: (-num[i], i))
    log = open('step2_dual_%s.log' % solver, 'w')
    print(json.dumps({'start': time.ctime(), 'solver': solver, 'support': len(words), 'numerator_total': total,
                      'cg_dual_matches_exact_numerators': bool(agree)}), file=log, flush=True)
    cache = {}
    stats = {'sdp': 0, 'infeasible_certified': 0, 'feasible_or_uncertified': 0, 'min_margin': 1e9,
             'min_dist_infeasible': 1e9, 'max_dist_feasible': 0.0, 'uncertified_with_d_gt_1e-6': 0}

    def infeasible(E):
        if E in cache:
            return cache[E]
        if E == 0:
            cache[E] = True
            stats['infeasible_certified'] += 1
            return True
        stats['sdp'] += 1
        d, th = g.separator(E, solver=solver)
        res = False
        if d is not None and d > 1e-7:
            ok, marg, info = g.verify_separator(E, th)
            if ok:
                res = True
                stats['infeasible_certified'] += 1
                stats['min_margin'] = min(stats['min_margin'], marg)
                stats['min_dist_infeasible'] = min(stats['min_dist_infeasible'], d)
            else:
                stats['uncertified_with_d_gt_1e-6'] += 1
        if not res:
            stats['feasible_or_uncertified'] += 1
            stats['max_dist_feasible'] = max(stats['max_dist_feasible'], 0.0 if d is None else d)
        cache[E] = res
        return res

    violations = []
    best = [0, None]
    nodes = [0]

    def rec(start, T, n, E):
        nodes[0] += 1
        for q in range(start, len(words)):
            w = words[q]
            E2 = E & g.gen_of_word[w]
            if infeasible(E2):
                continue
            n2 = n + num[w]
            T2 = T + [w]
            if n2 > best[0]:
                best[0], best[1] = n2, list(T2)
            if n2 >= 19:
                violations.append({'T': T2, 'numerator': n2})
                print(json.dumps({'VIOLATION': T2, 'numerator': n2}), file=log, flush=True)
                continue
            rest = sum(num[w2] for w2 in words[q + 1:] if E2 & g.gen_of_word[w2])
            if n2 + rest >= 19:
                rec(q + 1, T2, n2, E2)

    rec(0, [], 0, (1 << g.ng) - 1)
    out = {'solver': solver, 'support_words': words, 'numerators_over_18': {str(w): num[w] for w in words},
           'numerator_total': total, 'sum_mu': total / 18.0,
           'cg_dual_matches_exact_numerators': bool(agree),
           'max_feasible_numerator_found': best[0], 'argmax_feasible_set': best[1],
           'violations': violations, 'nodes': nodes[0], 'stats': stats,
           'farley_bound': (total / 18.0) / max(1.0, best[0] / 18.0) if not violations else None,
           'time': round(time.time() - t0, 1)}
    print(json.dumps({k: v for k, v in out.items() if k not in ('support_words', 'numerators_over_18')}), file=log, flush=True)
    json.dump(out, open('step2_dual_%s.json' % solver, 'w'), indent=1)
