#!/usr/bin/env python3
"""F1-4 audit, job A: reproduce the CEGAR pool (pool_big600 + the 21 column files
that existed when cegar_pool300.json was written at 06:48:39), its geometry-free
LP / MILP, an EXACT integer LP-dual certificate that the pool has no 6-cover,
an exact check of the track's rational invariant weights on every pool column,
and a planted-6-cover positive control for the MILP.
Writes only into this folder."""
import os, sys, json, time
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
from fractions import Fraction
import numpy as np

LAND = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, LAND)
from fl_common import Setup, NW, bits_to_bool, bool_to_bits, popcount  # noqa

FILES21 = ['cols_I3', 'cols_R1', 'cols_R14', 'cols_R2', 'cols_R20', 'cols_R3', 'cols_R30', 'cols_R4', 'cols_R5',
           'cols_R6', 'cols_X0', 'cols_X10', 'cols_X8', 'cols_d334', 'cols_mid_X0', 'cols_mid_X10', 'cols_mid_X8',
           'cols_mid_d334', 'cols_seg0.3083', 'cols_seg0.3167', 'cols_seg0.3250']


def load_sets(path, min_size):
    d = np.load(path)
    out = []
    for r in d['packed']:
        b = np.unpackbits(r)[:NW].astype(bool)
        if b.sum() >= min_size:
            out.append(b)
    return out


def lp_milp(colbool, tl=300):
    from scipy.optimize import linprog, milp, LinearConstraint, Bounds
    from scipy import sparse
    A = sparse.csr_matrix(colbool.T.astype(float))
    N = colbool.shape[0]
    lp = linprog(np.ones(N), A_ub=-A, b_ub=-np.ones(NW), bounds=(0, None), method='highs')
    y = np.maximum(-lp.ineqlin.marginals, 0)
    res = milp(np.ones(N), constraints=LinearConstraint(A, lb=np.ones(NW), ub=np.inf), integrality=np.ones(N),
               bounds=Bounds(0, 1), options={'time_limit': tl, 'disp': False})
    sel = None if res.x is None else [j for j in range(N) if res.x[j] > 0.5]
    return float(lp.fun), y, (None if res.x is None else int(round(res.fun))), getattr(res, 'mip_dual_bound', None), sel, str(res.message)


def exact_dual_cert(colbool, y, D=10 ** 9):
    """Integer certificate: y_int = floor(y*D) >= 0; every column sum <= M; then any cover
    needs >= sum(y_int)/M columns.  Exact integer arithmetic."""
    yi = np.floor(np.maximum(y, 0) * D).astype(np.int64)
    colsum = colbool.astype(np.int64) @ yi          # exact int64 (max ~ 2187*1e9 < 9.2e18)
    M = int(colsum.max())
    tot = int(yi.sum())
    bound = Fraction(tot, M)
    return {'D': D, 'sum_y_int': tot, 'max_column_sum': M, 'lower_bound_on_cover': float(bound),
            'lower_bound_exact': '%d/%d' % (bound.numerator, bound.denominator),
            'no_6_cover_proved': tot > 6 * M, 'support_words': int((yi > 0).sum())}


def main():
    t0 = time.time()
    rep = {'note': 'F1-4 audit job A (numerical LP/MILP + exact integer dual certificate)'}
    S = Setup()
    sym = S.symmetries()
    rep['n_sym'] = len(sym)
    # ---------- base pool exactly as cegar.load_pool (set of bitmasks)
    base = {}
    src = {}
    for b in load_sets(os.path.join(LAND, 'pool_big600.npz'), 300):
        T = bool_to_bits(b); base[T] = 1; src.setdefault(T, set()).add('pool_big600')
    per_file = {}
    for f in FILES21:
        L = load_sets(os.path.join(LAND, 'cols', f + '.npz'), 300)
        per_file[f] = len(L)
        for b in L:
            T = bool_to_bits(b); base[T] = 1; src.setdefault(T, set()).add(f)
    rep['base_pool'] = len(base)
    rep['per_file_ge300'] = per_file
    n600 = sum(1 for T in base if 'pool_big600' in src[T])
    rep['base_from_pool_big600'] = n600
    rep['base_only_from_cols'] = sum(1 for T in base if 'pool_big600' not in src[T])
    # ---------- closure under symmetry
    cols = set()
    for T in base:
        for s in sym:
            cols.add(S.perm_mask(T, s['word_perm']))
    Tl = sorted(cols, key=lambda T: (-popcount(T), T))
    N = len(Tl)
    rep['pool_closed_under_symmetry'] = N
    sizes = np.array([popcount(T) for T in Tl])
    rep['pool_size_range'] = [int(sizes.min()), int(sizes.max())]
    # every pool column is a closed set (closure(elig(T)) == T) -- structural sanity
    nonclosed = sum(1 for T in Tl if S.closure(S.elig(T)) != T)
    rep['pool_columns_not_closed'] = nonclosed
    colbool = np.array([bits_to_bool(T) for T in Tl])
    rep['uncovered_words'] = int((~colbool.any(axis=0)).sum())
    print('pool', len(base), N, 'nonclosed', nonclosed, '%.0fs' % (time.time() - t0), flush=True)
    # ---------- LP / MILP
    lpv, y, mv, mdb, sel, msg = lp_milp(colbool)
    rep['lp'] = lpv; rep['milp'] = mv; rep['milp_dual_bound'] = mdb; rep['milp_msg'] = msg
    if sel is not None:
        cov = colbool[sel].any(axis=0).all()
        rep['milp_cover_sizes'] = sorted([int(sizes[j]) for j in sel], reverse=True)
        rep['milp_cover_covers_all_words'] = bool(cov)
        rep['milp_cover_gens'] = [S.gen_list(S.elig(Tl[j])) for j in sel]
    print('lp', lpv, 'milp', mv, mdb, '%.0fs' % (time.time() - t0), flush=True)
    # ---------- exact dual certificate
    rep['exact_dual_certificate'] = exact_dual_cert(colbool, y)
    np.save(os.path.join(OUT, 'vA_dual_y.npy'), y)
    print('cert', rep['exact_dual_certificate'], flush=True)
    # ---------- the track's rational invariant weights (uniform_bound_certificate_data.json)
    ub = json.load(open(os.path.join(LAND, 'uniform_bound_certificate_data.json')))
    den = 1
    wf = {}
    for e in ub['weights']:
        q = Fraction(e['weight']); wf[int(e['word_index'])] = q
        den = den * q.denominator // np.gcd(den, q.denominator)
    wint = np.zeros(NW, dtype=np.int64)
    for w, q in wf.items():
        wint[w] = q.numerator * (den // q.denominator)
    tot = Fraction(int(wint.sum()), den)
    cs = colbool.astype(np.int64) @ wint
    rep['track_weights'] = {'n_words_weighted': len(wf), 'total': str(tot), 'max_column_weight': str(Fraction(int(cs.max()), den)),
                            'n_columns_weight_gt_1': int((cs > den).sum()),
                            'implies_cover_ge_7': bool(tot == 7 and cs.max() <= den)}
    print('track weights', rep['track_weights'], flush=True)
    # ---------- positive control: plant a 6-cover (merge two columns of the 7-cover)
    if sel is not None and len(sel) == 7:
        merged = colbool[sel[0]] | colbool[sel[1]]
        cb2 = np.vstack([colbool, merged[None, :]])
        lpv2, _, mv2, mdb2, sel2, _ = lp_milp(cb2)
        rep['positive_control_planted_6cover'] = {'lp': lpv2, 'milp': mv2, 'dual_bound': mdb2,
                                                  'uses_planted_column': (sel2 is not None and cb2.shape[0] - 1 in sel2)}
        # second control: drop the cover's largest column's words from the requirement -> 6 should suffice
        keep = ~colbool[sel[0]]
        from scipy.optimize import milp, LinearConstraint, Bounds
        from scipy import sparse
        A = sparse.csr_matrix(colbool[:, keep].T.astype(float))
        r3 = milp(np.ones(N), constraints=LinearConstraint(A, lb=np.ones(int(keep.sum())), ub=np.inf),
                  integrality=np.ones(N), bounds=Bounds(0, 1), options={'time_limit': 120, 'disp': False})
        rep['positive_control_drop_one_column_words'] = {'milp': None if r3.x is None else int(round(r3.fun)),
                                                         'dual_bound': getattr(r3, 'mip_dual_bound', None)}
        print('controls', rep['positive_control_planted_6cover'], rep['positive_control_drop_one_column_words'], flush=True)
    np.savez_compressed(os.path.join(OUT, 'vA_pool3359.npz'), packed=np.array([np.packbits(b) for b in colbool]))
    rep['time_s'] = round(time.time() - t0, 1)
    json.dump(rep, open(os.path.join(OUT, 'vA_repro.json'), 'w'), indent=1)
    print('DONE', rep['time_s'], flush=True)


if __name__ == '__main__':
    main()
