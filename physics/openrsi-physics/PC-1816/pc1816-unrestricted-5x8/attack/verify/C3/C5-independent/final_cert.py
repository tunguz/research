"""Exact certification of the CG result at G = I.
 (1) rational dual pi: sum = 21/2, and EVERY POVM-excludable T has pi(T) <= 1
     (exhaustive DFS over subsets of supp(pi); pruning only by exact rational
     infeasibility certificates K or by the exact bound pi(T)+rest <= 1; every
     node with pi(T) > 1 must carry an exact certificate)  => frac cover >= 10.5
 (2) rational primal x of value 21/2 over exactly verified columns
 (3) integer cover of size 11 over exactly verified columns (+ LP => >= 11)."""
import json, sys, time
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
import c5lib as L
import povm_oracle as P
import cg

cfg = L.Cfg(L.real_analogue())
o = P.Oracle(cfg)
st = json.load(open('cg_state.json'))
cols = [int(c) for c in st['cols']]
kinds = st['kinds']
val, x, pi = cg.lp(cfg, cols)
res = {'lp_float': val, 'ncols': len(cols)}
piq = [Fr(p).limit_denominator(64) if p > 1e-9 else Fr(0) for p in pi]
res['pi_sum'] = str(sum(piq))
res['pi_values'] = sorted({str(p) for p in piq if p})
res['pi_support'] = sum(1 for p in piq if p)
viol = [j for j, c in enumerate(cols) if sum(piq[w] for w in range(cfg.nw) if (c >> w) & 1) > 1]
res['dual_violations_on_columns'] = len(viol)
print(res, flush=True)
# ---- (1) exhaustive exact DFS
words = sorted([w for w in range(cfg.nw) if piq[w] > 0], key=lambda w: -piq[w])
suf = [Fr(0)] * (len(words) + 1)
for k in range(len(words) - 1, -1, -1):
    suf[k] = suf[k + 1] + piq[words[k]]
stats = {'nodes': 0, 'heavy_certified': 0, 'light_certified': 0, 'light_feasible': 0, 'violations': [], 'undecided': 0}
maxfeas = [Fr(0), None]
def exact_infeasible(E):
    for Kq in o.certs:
        if o.cert_ok(Kq, E):
            return True
    d, K = o.margin(E)
    if d is not None and d > 1e-7:
        Kq = o.round_cert(K, E)
        if Kq is not None:
            o.certs.append(Kq)
            return True
    return False
def dfs(start, T, E, v):
    for k in range(start, len(words)):
        if v + suf[k] <= 1:
            return
        w = words[k]
        E2 = E & o.Ew[w]
        v2 = v + piq[w]
        T2 = T | (1 << w)
        stats['nodes'] += 1
        if v2 > 1:
            if exact_infeasible(E2):
                stats['heavy_certified'] += 1
                continue
            stats['violations'].append([cfg.words[u] for u in range(cfg.nw) if (T2 >> u) & 1])
            continue
        if exact_infeasible(E2):
            stats['light_certified'] += 1
            continue
        stats['light_feasible'] += 1
        if v2 > maxfeas[0]:
            maxfeas[0], maxfeas[1] = v2, T2
        dfs(k + 1, T2, E2, v2)
t = time.time()
dfs(0, 0, o.ALL, Fr(0))
stats['time'] = round(time.time() - t, 1)
stats['n_exact_certs'] = len(o.certs)
stats['max_pi_over_explored_feasible'] = str(maxfeas[0])
res['dual_dfs'] = {k: (v if k != 'violations' else v[:5]) for k, v in stats.items()}
res['n_violations'] = len(stats['violations'])
print(res['dual_dfs'], flush=True)
# ---- (2) exact primal
sup = [j for j in range(len(cols)) if x[j] > 1e-9]
xq = {j: Fr(x[j]).limit_denominator(64) for j in sup}
cover_ok = all(sum(xq[j] for j in sup if (cols[j] >> w) & 1) >= 1 for w in range(cfg.nw))
res['primal'] = {'support': len(sup), 'sum': str(sum(xq.values())), 'covers_exactly': cover_ok,
                 'values': sorted({str(v) for v in xq.values()}),
                 'support_kinds': [kinds[j] for j in sup], 'support_sizes': [L.popcount(cols[j]) for j in sup]}
# exact POVM verification of every primal-support column (also projective ones)
ok = []
for j in sup:
    E = o.E_of(cols[j])
    d = o.exact_decomp(E) or o.exact_decomp(E, maxc=8)
    ok.append(d is not None)
res['primal']['support_cols_exactly_excludable'] = all(ok)
print(res['primal'], flush=True)
# ---- (3) integer cover
A = cg.amat(cfg, cols)
r = milp(np.ones(len(cols)), constraints=LinearConstraint(A, lb=np.ones(cfg.nw), ub=np.inf),
         integrality=np.ones(len(cols)), bounds=Bounds(0, 1), options={'time_limit': 120})
sel = [j for j in range(len(cols)) if r.x[j] > 0.5]
u = 0
for j in sel:
    u |= cols[j]
okc = []
covdec = []
for j in sel:
    E = o.E_of(cols[j])
    d = o.exact_decomp(E) or o.exact_decomp(E, maxc=8)
    okc.append(d is not None)
    covdec.append({'kind': kinds[j], 'size': L.popcount(cols[j]),
                   'decomp': None if d is None else [[list(v), str(c)] for v, c in d]})
res['integer_cover'] = {'size': len(sel), 'covers_all_words': u == cfg.FULL, 'all_exactly_excludable': all(okc),
                        'composition': sorted([(kinds[j], L.popcount(cols[j])) for j in sel], key=lambda z: (z[0], -z[1]))}
print(res['integer_cover'], flush=True)
res['integer_cover_columns'] = covdec
res['dual_support_words'] = [[list(cfg.words[w]), str(piq[w])] for w in range(cfg.nw) if piq[w]]
res['exact_certificates_K'] = [[[str(e) for e in row] for row in Kq] for Kq in o.certs]
json.dump(res, open('final_cert_results.json', 'w'), indent=1, default=str)
