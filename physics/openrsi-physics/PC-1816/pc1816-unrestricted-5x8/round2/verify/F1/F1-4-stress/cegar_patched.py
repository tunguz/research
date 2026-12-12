#!/usr/bin/env python3
"""[COPY of landscape/cegar.py for the F1-4 positive control; only change: int() cast in the word clauses]
CEGAR search for a 7x6 game: six closed word sets (columns), feasible at one
common marginal G, covering all 2187 words.
master: SAT (CaDiCaL) over pool columns: every word covered, at most K columns,
        no learned infeasible subset.
check : SOCP  exists G (Tr G = 1) in the intersection of the chosen cones
        cone(elig T_j)  (G in W is then automatic).
learn : minimal infeasible subset by deletion, plus all images under the
        72-element symmetry group.
Pool: closed sets from files (packed bit arrays), closed under symmetry.
Numerical (Clarabel); any positive is re-verified separately."""
import argparse, json, os, sys, time
import numpy as np
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape')
from fl_common import *


def load_pool(S, files, min_size):
    Ts = set()
    for f in files:
        d = np.load(f)
        for r in d['packed']:
            b = np.unpackbits(r)[:NW].astype(bool)
            if b.sum() >= min_size:
                Ts.add(bool_to_bits(b))
    return Ts


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--pool', nargs='+', required=True)
    ap.add_argument('--min-size', type=int, default=100)
    ap.add_argument('--K', type=int, default=6)
    ap.add_argument('--out', required=True)
    ap.add_argument('--minutes', type=float, default=60)
    args = ap.parse_args()
    S = Setup(); sym = S.symmetries()
    t0 = time.time()
    base = load_pool(S, args.pool, args.min_size)
    # close under symmetry; map T -> (E)
    cols = {}
    for T in base:
        E = S.elig(T)
        for s in sym:
            T2 = S.perm_mask(T, s['word_perm'])
            if T2 not in cols:
                cols[T2] = S.perm_gens(E, s['gen_perm'])
    Tl = sorted(cols.keys(), key=lambda T: -popcount(T))
    N = len(Tl)
    idx = {T: j for j, T in enumerate(Tl)}
    sizes = [popcount(T) for T in Tl]
    print('pool base', len(base), 'closed under symmetry', N, 'max size', sizes[0], '%.0fs' % (time.time() - t0), flush=True)
    # image of column j under each symmetry
    img = np.zeros((len(sym), N), dtype=np.int64)
    for j, T in enumerate(Tl):
        for k, s in enumerate(sym):
            img[k, j] = idx[S.perm_mask(T, s['word_perm'])]
    log = open(args.out + '.log', 'a')
    # geometry-free check: MILP min cover over the pool
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy import sparse
    colbool = np.array([bits_to_bool(T) for T in Tl])
    cover_ok = colbool.any(axis=0)
    rec = {'pool': N, 'uncoverable_words_by_pool': int((~cover_ok).sum())}
    if (~cover_ok).any():
        rec['verdict'] = 'pool does not cover all words'
        print(json.dumps(rec)); json.dump(rec, open(args.out, 'w')); return
    A = sparse.csr_matrix(colbool.T.astype(float))
    from scipy.optimize import linprog
    lp = linprog(np.ones(N), A_ub=-A, b_ub=-np.ones(NW), bounds=(0, None), method='highs')
    rec['geometry_free_lp'] = float(lp.fun)
    res = milp(np.ones(N), constraints=LinearConstraint(A, lb=np.ones(NW), ub=np.inf), integrality=np.ones(N),
               bounds=Bounds(0, 1), options={'time_limit': 120, 'disp': False})
    rec['geometry_free_milp'] = None if res.x is None else int(round(res.fun))
    rec['geometry_free_milp_dual'] = getattr(res, 'mip_dual_bound', None)
    print(json.dumps(rec), flush=True); print(json.dumps(rec), file=log, flush=True)
    if rec['geometry_free_milp_dual'] is not None and rec['geometry_free_milp_dual'] > args.K + 1e-6:
        rec['verdict'] = 'no %d-cover even ignoring the common G' % args.K
        json.dump(rec, open(args.out, 'w'), indent=1); print(rec['verdict']); return
    # SAT master
    from pysat.solvers import Solver
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    vp = IDPool(start_from=N + 1)
    sat = Solver(name='cadical195')
    for w in range(NW):
        sat.add_clause([int(j) + 1 for j in np.nonzero(colbool[:, w])[0]])  # PATCH: numpy int64 -> int (pysat TypeError)
    card = CardEnc.atmost(lits=list(range(1, N + 1)), bound=args.K, vpool=vp, encoding=EncType.seqcounter)
    for c in card.clauses:
        sat.add_clause(c)
    feas_cache = {}
    def check(J):
        key = tuple(sorted(J))
        if key in feas_cache:
            return feas_cache[key]
        P = GProblem(S)
        for j in J:
            P.add_cone(cols[Tl[j]])
        st, G, obj, sol = P.solve(D=None, max_iter=300)
        ok = ('Solved' in st) and ('Almost' not in st)
        r = (ok, st, G)
        feas_cache[key] = r
        return r
    learned = set()
    it = 0
    found = None
    while True:
        it += 1
        if not sat.solve():
            rec['verdict'] = 'UNSAT: no %d-cover from this pool with a common G' % args.K
            break
        model = sat.get_model()
        J = [v - 1 for v in model[:N] if v > 0]
        ok, st, G = check(J)
        if ok:
            found = (J, G)
            rec['verdict'] = 'FOUND candidate cover'
            break
        # deletion filter
        core = list(J)
        for j in list(J):
            trial = [x for x in core if x != j]
            if not trial:
                continue
            ok2, st2, _ = check(trial)
            if not ok2:
                core = trial
        # add clause for core and images
        nnew = 0
        for k in range(len(sym)):
            cimg = tuple(sorted(int(img[k, j]) for j in core))
            if cimg in learned:
                continue
            learned.add(cimg)
            sat.add_clause([-(j + 1) for j in cimg])
            nnew += 1
        if it % 20 == 0 or it < 10:
            msg = {'iter': it, 'chosen': len(J), 'core': len(core), 'core_sizes': [sizes[j] for j in core], 'learned': len(learned), 't': round(time.time() - t0, 1)}
            print(json.dumps(msg), flush=True); print(json.dumps(msg), file=log, flush=True)
        if time.time() - t0 > args.minutes * 60:
            rec['verdict'] = 'time limit'
            break
    rec.update({'iters': it, 'learned': len(learned), 'time': round(time.time() - t0, 1)})
    if found:
        J, G = found
        rec['cover'] = [{'size': sizes[j], 'gens': S.gen_list(cols[Tl[j]])} for j in J]
        rec['G'] = [[[float(z.real), float(z.imag)] for z in row] for row in G]
        rec['eig'] = np.linalg.eigvalsh(G).tolist()
        np.savez_compressed(args.out + '.cover.npz', packed=np.array([np.packbits(bits_to_bool(Tl[j])) for j in J]))
    # core size histogram
    from collections import Counter
    rec['learned_core_sizes'] = dict(Counter(len(c) for c in learned))
    json.dump(rec, open(args.out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in rec.items() if k != 'cover'}), flush=True)

if __name__ == '__main__':
    main()
