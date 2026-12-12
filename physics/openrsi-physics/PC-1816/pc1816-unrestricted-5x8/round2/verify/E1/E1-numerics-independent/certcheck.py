"""Second pass with the OTHER conic solver (Clarabel via cvxpy, my own formulation) and explicit
verification of every separating certificate h:  accept 'not excludable' only if
Tr H + 3 max(0, -worst) < -1e-6, where worst = min over eligible lines of v^dag H v and over
eligible planes of lambda_min(U^dag H U)  (then H + max(0,-worst) I is an exact-margin separator up
to float rounding).  Accept 'excludable' only if the solver value is > -1e-7.
Part 1: all 7,790 pair orbits.  Part 2: the 205 heavy cliques of the 126-word test.
Part 3 (umax): every maximal closed set of support >= 145, re-enumerated, Clarabel/HiGHS + verified h.
Usage: certcheck.py part"""
import json, sys, time, os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np

def lp_cert(L, E):
    from scipy.optimize import linprog
    Ls = [g for g in L.bits(E) if g < L.NL]
    res = linprog(L.TRROW, A_ub=-L.LROW[Ls], b_ub=np.zeros(len(Ls)), bounds=[(-1, 1)] * 9, method='highs')
    return float(res.fun), np.array(res.x)

def decide(L, O, E):
    if (E >> L.NL) == 0:
        v, h = lp_cert(L, E)
    else:
        v, h = O.value(E, solver='CLARABEL')
    tr, worst = O.certify(E, h)
    robust = tr + 3 * max(0.0, -worst)
    if robust < -1e-6:
        return 'I', v, robust
    if v > -1e-7:
        return 'C', v, robust
    return '?', v, robust

def branch(j):
    import e1lib as L
    O = L.Oracle('CLARABEL')
    NG, HIT = L.NG, L.HIT
    ALLW = (1 << L.NW) - 1
    NOTHIT = [ALLW & ~h for h in HIT]
    pc = int.bit_count
    def closure(T):
        E = 0
        for g in range(NG):
            if not (T & NOTHIT[g]):
                E |= 1 << g
        return E
    st = dict(j=j, maximal145=0, verified_infeasible=0, feasible=0, undecided=0, worst_robust=-9.0)
    def rec(E, T, core, sup):
        max145 = True
        for g in range(NG):
            if not (E >> g) & 1 and pc(T & HIT[g]) >= 145:
                max145 = False
                break
        if max145:
            st['maximal145'] += 1
            d, v, rb = decide(L, O, E)
            st['worst_robust'] = max(st['worst_robust'], rb)
            if d == 'I': st['verified_infeasible'] += 1
            elif d == 'C': st['feasible'] += 1
            else: st['undecided'] += 1
        for k in range(core + 1, NG):
            if (E >> k) & 1:
                continue
            T2 = T & HIT[k]
            if pc(T2) < 145:
                continue
            E2 = closure(T2)
            low = (1 << k) - 1
            if (E2 & low) != (E & low):
                continue
            rec(E2, T2, k, pc(T2))
    T2 = ALLW & HIT[j]
    E2 = closure(T2)
    if (E2 & ((1 << j) - 1)) == 0 and pc(T2) >= 145:
        rec(E2, T2, j, pc(T2))
    return st

if __name__ == '__main__':
    part = sys.argv[1]
    import e1lib as L
    t0 = time.time()
    if part == 'pairs':
        O = L.Oracle('CLARABEL')
        perms = json.load(open('sym_perms.json'))['perms']
        mine = json.load(open('pairs_mine.json'))
        adj = [int(x, 16) for x in mine['adj']]
        seen = set(); cnt = {'I': 0, 'C': 0, '?': 0}; agree = 0; tot_inc = 0; worst_I = -9; best_C = 9
        for u in range(L.NW):
            for v in range(u + 1, L.NW):
                if (u, v) in seen:
                    continue
                imgs = set()
                for p in perms:
                    a, b = p[u], p[v]; imgs.add((a, b) if a < b else (b, a))
                seen |= imgs
                d, val, rb = decide(L, O, L.ELIG[u] & L.ELIG[v])
                cnt[d] += 1
                prev = 'I' if (adj[u] >> v) & 1 else 'C'
                agree += (d == prev)
                if d == 'I':
                    tot_inc += len(imgs); worst_I = max(worst_I, rb)
                if d == 'C':
                    best_C = min(best_C, val)
        out = dict(pair_orbits=sum(cnt.values()), counts=cnt, agree_with_SCS_HiGHS_run=agree, incompatible_pairs=tot_inc,
                   largest_robust_value_among_verified_infeasible=worst_I, smallest_value_among_feasible=best_C, time_s=round(time.time() - t0, 1))
        print(json.dumps(out), flush=True); json.dump(out, open('certcheck_pairs.json', 'w'), indent=1)
    elif part == 'heavy':
        O = L.Oracle('CLARABEL')
        perms = json.load(open('sym_perms.json'))['perms']
        orb, orbits = L.word_orbits(perms)
        WT = {0: 4, 2: 20, 4: 24, 5: 4, 6: 1}
        W0 = sorted(w for k in WT for w in orbits[k]); wt = {w: WT[orb[w]] for w in W0}
        adj = [int(x, 16) for x in json.load(open('pairs_mine.json'))['adj']]
        W0m = sum(1 << w for w in W0)
        comp = {w: (W0m & ~adj[w]) & ~(1 << w) for w in W0}
        heavy = []
        def dfs(C, cw, cand):
            x = cand
            while x:
                low = x & -x; v = low.bit_length() - 1; x ^= low
                if cw + wt[v] > 24: heavy.append(C + [v])
                else: dfs(C + [v], cw + wt[v], cand & comp[v] & ~((low << 1) - 1))
        dfs([], 0, W0m)
        res = [decide(L, O, L.gens_of(sum(1 << v for v in h))) for h in heavy]
        # also the incompatible pairs inside W0 re-decided with verified certificates
        pr = [decide(L, O, L.ELIG[a] & L.ELIG[b]) for i, a in enumerate(W0) for b in W0[i + 1:] if (adj[a] >> b) & 1]
        out = dict(heavy=len(heavy), heavy_verified_infeasible=sum(r[0] == 'I' for r in res), heavy_max_robust=max(r[2] for r in res),
                   W0_incompatible_pairs=len(pr), W0_pairs_verified_infeasible=sum(r[0] == 'I' for r in pr), W0_pairs_max_robust=max(r[2] for r in pr),
                   time_s=round(time.time() - t0, 1))
        print(json.dumps(out), flush=True); json.dump(out, open('certcheck_heavy.json', 'w'), indent=1)
    elif part == 'umax':
        import multiprocessing as mp
        with mp.get_context('spawn').Pool(2) as pool:
            sts = list(pool.imap_unordered(branch, list(range(L.NG)), chunksize=1))
        tot = {k: sum(s[k] for s in sts) for k in ('maximal145', 'verified_infeasible', 'feasible', 'undecided')}
        out = dict(totals=tot, worst_robust=max(s['worst_robust'] for s in sts), branches=len(sts), time_s=round(time.time() - t0, 1))
        print(json.dumps(out), flush=True); json.dump(out, open('certcheck_umax.json', 'w'), indent=1)
