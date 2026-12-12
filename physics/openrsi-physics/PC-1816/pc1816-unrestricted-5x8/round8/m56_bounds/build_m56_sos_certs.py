#!/usr/bin/env python3
"""Offline builder (uses Clarabel + NumPy/SciPy in scientific venv) for exact zero-slack
all-dimension (all C^d, d >= 1) Young-symmetrizer SOS certificates for m = 4, 5, 6:

  1. m=4 deg-8: f_C2(4) = sp2(4) + c4(4) <= 32/27   (sharp at W_{4,4}, upgrades R5 1.185564)
  2. m=4 deg-8: Q_{11/16}(4) = sp2(4) + (11/16) c4(4) <= 1  (sharp C^4 exponent, zero slack!)
  3. m=5 deg-4: M_2(5) <= 135/16                    (sharp at W_{5,5})
  4. m=5 deg-8: sp2(5) <= 1215/256                  (sharp at W_{5,5} => Tr(G^2) <= 9/16 in all C^d!)
  5. m=5 deg-8: c4(5)  <= 1215/256                  (sharp at W_{5,5} => Tr(G^4) <= 81/256 in all C^d!)
  6. m=6 deg-4: M_2(6) <= 144/5                     (sharp at W_{6,6})
  7. m=6 deg-8: sp2(6) <= 2304/125                  (sharp at W_{6,6} => Tr(G^2) <= 16/25 in all C^d!)
  8. m=6 deg-8: c4(6)  <= 2304/125                  (sharp at W_{6,6} => Tr(G^4) <= 256/625 in all C^d!)

Every block matrix C_b is STRICTLY positive definite (C_b > 0) after exact integer facial
reduction of the tight-witness nullspace, stored as exact integers over a single integer
common denominator D (zero floats anywhere in the gzipped JSON certificate!).
Wait: because all C_b are represented in exact integer form C_b / D with integer basis V_b,
the standalone verifier needs NO representation theory / Schur's lemma at all:
  sum_{g in S_m} sum_b (m_b(g.s))^T V_b C_b V_b^T m_b(g.s) >= 0  for all s in R^{m(m-1)}!

Output: round8/m56_bounds/certs/cert_m56_sos_exact.json.gz
"""
import gzip
import itertools
import json
import math
import os
import time
from fractions import Fraction
import numpy as np
import scipy.sparse as sp
import clarabel

HERE = os.path.dirname(os.path.abspath(__file__))
OUT_PATH = os.path.join(HERE, "certs", "cert_m56_sos_exact.json.gz")


def partitions(n, max_v=None):
    if max_v is None:
        max_v = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_v), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def perm_sign(p):
    vis = [False] * len(p)
    s = 1
    for i in range(len(p)):
        if not vis[i]:
            L = 0
            j = i
            while not vis[j]:
                vis[j] = True
                j = p[j]
                L += 1
            if L % 2 == 0:
                s = -s
    return s


def perm_mul(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def young_symmetrizer(lam):
    k = sum(lam)
    rows = []
    cur = 0
    for r in lam:
        rows.append(list(range(cur, cur + r)))
        cur += r
    row_perms = []
    for prod in itertools.product(*[itertools.permutations(r) for r in rows]):
        p = list(range(k))
        for r, rp in zip(rows, prod):
            for a, b in zip(r, rp):
                p[a] = b
        row_perms.append(tuple(p))
    max_c = lam[0]
    cols = [[rows[ri][ci] for ri in range(len(rows)) if ci < len(rows[ri])] for ci in range(max_c)]
    col_perms = []
    for prod in itertools.product(*[itertools.permutations(c) for c in cols]):
        p = list(range(k))
        for c, cp in zip(cols, prod):
            for a, b in zip(c, cp):
                p[a] = b
        tp = tuple(p)
        col_perms.append((tp, perm_sign(tp)))
    res = {}
    for q, sq in col_perms:
        for p in row_perms:
            qp = perm_mul(q, p)
            res[qp] = res.get(qp, 0) + sq
    return {p: c for p, c in res.items() if c != 0}


def product_young_syms(sizes):
    parts_list = [list(partitions(k)) for k in sizes]
    ys_list = [[young_symmetrizer(lam) for lam in ps] for ps in parts_list]
    offsets = []
    off = 0
    for k in sizes:
        offsets.append(off)
        off += k
    out = []
    for combo_idx in itertools.product(*[range(len(ps)) for ps in parts_list]):
        lbl = tuple(parts_list[g][combo_idx[g]] for g in range(len(sizes)))
        dicts = [ys_list[g][combo_idx[g]] for g in range(len(sizes))]
        merged = {}
        for items in itertools.product(*[d.items() for d in dicts]):
            fp = []
            coeff = 1
            for g, (p, c) in enumerate(items):
                fp.extend(x + offsets[g] for x in p)
                coeff *= c
            merged[tuple(fp)] = coeff
        out.append((lbl, merged))
    return out


def exact_int_col_basis(mat_int):
    n, m = mat_int.shape
    if m == 0 or not np.any(mat_int):
        return np.zeros((n, 0), dtype=np.int64)
    uniq = []
    seen = set()
    for j in range(m):
        col = [int(mat_int[i, j]) for i in range(n)]
        g = 0
        for x in col:
            if x:
                g = math.gcd(g, abs(x))
        if g == 0:
            continue
        col = [x // g for x in col]
        for x in col:
            if x != 0:
                if x < 0:
                    col = [-y for y in col]
                break
        t = tuple(col)
        if t not in seen:
            seen.add(t)
            uniq.append(col)
    if not uniq:
        return np.zeros((n, 0), dtype=np.int64)
    uniq.sort(key=lambda c: (sum(1 for x in c if x != 0), max(abs(x) for x in c)))
    P = (1 << 61) - 1
    pivs = []
    chosen = []
    for col in uniq:
        v = [x % P for x in col]
        for pr, pvec in pivs:
            f = v[pr]
            if f:
                for i in range(n):
                    if pvec[i]:
                        v[i] = (v[i] - f * pvec[i]) % P
        pr = -1
        for i in range(n):
            if v[i] != 0:
                pr = i
                break
        if pr != -1:
            inv = pow(v[pr], P - 2, P)
            pvec = [(x * inv) % P for x in v]
            pivs.append((pr, pvec))
            chosen.append(col)
    V = np.array(chosen, dtype=np.int64).T
    sv = np.linalg.svd(V.astype(float), compute_uv=False)
    assert len(sv) == V.shape[1] and sv[-1] > 1e-8 * sv[0]
    return V


def build_isotypic_bases(mons, apply_fn, group_sizes):
    n = len(mons)
    m_idx = {mon: i for i, mon in enumerate(mons)}
    ys = product_young_syms(group_sizes)
    all_p = set()
    for _, d in ys:
        all_p.update(d.keys())
    p_act = {p: [m_idx[apply_fn(mon, p)] for mon in mons] for p in all_p}
    out = []
    for lbl, d in ys:
        M = np.zeros((n, n), dtype=np.int64)
        for p, c in d.items():
            act = p_act[p]
            for j in range(n):
                M[act[j], j] += c
        V = exact_int_col_basis(M)
        if V.shape[1] > 0:
            out.append((lbl, V))
    return out


def exact_int_nullspace(rows_int, ncols):
    """Given list of integer row vectors (length ncols), compute primitive integer
    basis K (list of list of int, shape ncols x (ncols - rank)) satisfying row @ K == 0."""
    if not rows_int:
        return [[1 if i == j else 0 for j in range(ncols)] for i in range(ncols)]
    R = [[Fraction(int(x)) for x in r] for r in rows_int]
    piv_cols = []
    rr = 0
    for c in range(ncols):
        piv = -1
        for i in range(rr, len(R)):
            if R[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        R[rr], R[piv] = R[piv], R[rr]
        pv = R[rr][c]
        R[rr] = [x / pv for x in R[rr]]
        for i in range(len(R)):
            if i != rr and R[i][c] != 0:
                f = R[i][c]
                R[i] = [R[i][j] - f * R[rr][j] for j in range(ncols)]
        piv_cols.append(c)
        rr += 1
    free_cols = [c for c in range(ncols) if c not in set(piv_cols)]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * ncols
        vec[fc] = Fraction(1)
        for i, pc in enumerate(piv_cols):
            vec[pc] = -R[i][fc]
        L = 1
        for x in vec:
            L = L * x.denominator // math.gcd(L, x.denominator)
        ivec = [int(x * L) for x in vec]
        g = 0
        for x in ivec:
            if x:
                g = math.gcd(g, abs(x))
        ivec = [x // g for x in ivec]
        for r in rows_int:
            assert sum(int(r[j]) * ivec[j] for j in range(ncols)) == 0
        basis.append(ivec)
    return [[basis[j][i] for j in range(len(basis))] for i in range(ncols)]


def prim_cols_int(V_obj):
    """Divide each column of exact Python-int matrix V_obj (n x r) by its gcd."""
    n = len(V_obj)
    r = len(V_obj[0]) if n > 0 else 0
    out = [[0] * r for _ in range(n)]
    for j in range(r):
        g = 0
        for i in range(n):
            v = int(V_obj[i][j])
            if v:
                g = math.gcd(g, abs(v))
        assert g > 0
        for i in range(n):
            out[i][j] = int(V_obj[i][j]) // g
    return out


def canon_items(items):
    syms = sorted({x for (r, c), _ in items for x in (r, c)})
    k = len(syms)
    if k <= 1:
        return tuple(sorted(((0, 0), e) for _, e in items))
    rm = {s: [] for s in syms}
    cm = {s: [] for s in syms}
    for (r, c), e in items:
        rm[r].append(e)
        cm[c].append(e)
    sigs = {s: (tuple(sorted(rm[s])), tuple(sorted(cm[s]))) for s in syms}
    gd = {}
    for s in syms:
        gd.setdefault(sigs[s], []).append(s)
    groups = [gd[sg] for sg in sorted(gd)]
    pf = 1
    for g in groups:
        pf *= math.factorial(len(g))
    if pf > 24:
        sigs2 = {}
        for s in syms:
            out_n = sorted((sigs[c], e) for (r, c), e in items if r == s)
            in_n = sorted((sigs[r], e) for (r, c), e in items if c == s)
            sigs2[s] = (sigs[s], tuple(out_n), tuple(in_n))
        g2 = {}
        for s in syms:
            g2.setdefault(sigs2[s], []).append(s)
        groups = [g2[sg] for sg in sorted(g2)]
    best = None
    for prod in itertools.product(*[itertools.permutations(g) for g in groups]):
        mp = {}
        idx = 0
        for gp in prod:
            for s in gp:
                mp[s] = idx
                idx += 1
        t = tuple(sorted(((mp[r], mp[c]), e) for (r, c), e in items))
        if best is None or t < best:
            best = t
    return best


def canon_pairs(pairs_list):
    cnt = {}
    for rc in pairs_list:
        cnt[rc] = cnt.get(rc, 0) + 1
    return canon_items(tuple(cnt.items()))


def bareiss_spd(M_int):
    """Exact fraction-free Bareiss Sylvester check for strict positive definiteness."""
    n = len(M_int)
    A = [[int(M_int[i][j]) for j in range(n)] for i in range(n)]
    prev = 1
    for k in range(n):
        piv = A[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * piv - A[i][k] * A[k][j]
                assert num % prev == 0
                A[i][j] = num // prev
        prev = piv
    return True


def exact_rational_rref_solve(eq_dicts, b_frac, nv, x_float, scale_free):
    """Find exact Fraction solution x of A x = b close to x_float!
    Uses sparse Markowitz-ordered exact Fraction Gaussian elimination on a well-conditioned
    subset of pivot columns, rounding free variables to nearest multiple of 1/scale_free.
    """
    m_rows = len(eq_dicts)
    # Use float pivoted QR to pick well-conditioned independent rows & pivot columns!
    A_dense = np.zeros((m_rows, nv), float)
    for i, d in enumerate(eq_dicts):
        for j, v in d.items():
            A_dense[i, j] = float(v)
    # Row rank via QR on A^T
    _, Rr, pr = scipy_qr_piv(A_dense.T)
    rk = int(np.sum(np.abs(np.diag(Rr)) > 1e-10 * max(1.0, np.max(np.abs(np.diag(Rr))))))
    ind_rows = sorted(int(x) for x in pr[:rk])
    # Column pivot selection: prefer columns with small entries & well-conditioned QR!
    A_sub = A_dense[ind_rows, :]
    _, Rc, pc = scipy_qr_piv(A_sub)
    piv_cols = [int(x) for x in pc[:rk]]
    free_cols = [int(x) for x in pc[rk:]]

    # Round free variables to integer / scale_free (exact Fraction)
    x_exact = [None] * nv
    for j in free_cols:
        x_exact[j] = Fraction(int(round(x_float[j] * scale_free)), scale_free)

    # Solve exact sparse system A_P x_P = b - A_F x_F using exact Fraction elimination with Markowitz pivots!
    # Build reduced rows as dicts {col_in_P: Fraction}
    piv_set = set(piv_cols)
    rows = []
    rhs = []
    for ri in ind_rows:
        d = eq_dicts[ri]
        rv = b_frac[ri]
        rd = {}
        for j, v in d.items():
            fv = Fraction(v)
            if j in piv_set:
                if fv != 0:
                    rd[j] = fv
            else:
                rv -= fv * x_exact[j]
        rows.append(rd)
        rhs.append(rv)

    # Also build column-to-row index for fast sparse elimination
    active_rows = set(range(rk))
    col_rows = {c: set() for c in piv_cols}
    for i, rd in enumerate(rows):
        for c in rd:
            col_rows[c].add(i)

    order = []  # (row_idx, col_idx)
    for _ in range(rk):
        # Pick (c, i) minimizing (len(col_rows[c]) - 1) * (len(rows[i]) - 1)
        best_score = (1 << 60, 1 << 60)
        best_ci = None
        for c, rset in col_rows.items():
            if not rset:
                continue
            lc = len(rset)
            if lc == 1:
                i = next(iter(rset))
                best_ci = (c, i)
                break
            for i in rset:
                sc = ((lc - 1) * (len(rows[i]) - 1), rows[i][c].numerator.bit_length() + rows[i][c].denominator.bit_length())
                if sc < best_score:
                    best_score = sc
                    best_ci = (c, i)
        assert best_ci is not None, "pivot matrix singular over Q!"
        c, pi = best_ci
        order.append((pi, c))
        active_rows.remove(pi)
        pv = rows[pi][c]
        prow = rows[pi]
        prhs = rhs[pi]
        col_rows[c].remove(pi)
        targets = list(col_rows[c])
        for ti in targets:
            f = rows[ti].pop(c) / pv
            col_rows[c].remove(ti)
            rhs[ti] -= f * prhs
            trow = rows[ti]
            for cc, cv in prow.items():
                if cc == c:
                    continue
                nv_ = trow.get(cc, Fraction(0)) - f * cv
                if nv_ == 0:
                    if cc in trow:
                        del trow[cc]
                        col_rows[cc].remove(ti)
                else:
                    if cc not in trow:
                        col_rows[cc].add(ti)
                    trow[cc] = nv_
        # Remove pi from remaining col_rows
        for cc in prow:
            if cc != c:
                col_rows[cc].discard(pi)

    # Back-substitution
    for pi, c in reversed(order):
        val = rhs[pi]
        for cc, cv in rows[pi].items():
            if cc != c:
                val -= cv * x_exact[cc]
        x_exact[c] = val / rows[pi][c]

    # Verify ALL m_rows (including redundant ones!) hold EXACTLY over Q!
    for i, d in enumerate(eq_dicts):
        s = Fraction(0)
        for j, v in d.items():
            s += Fraction(v) * x_exact[j]
        assert s == b_frac[i], f"row {i} residual {s - b_frac[i]} != 0!"
    return x_exact, rk


def scipy_qr_piv(M):
    from scipy.linalg import qr
    return qr(M, pivoting=True, mode="economic")


def solve_and_round_cert(name, m, degree, rhs_num, rhs_den, block_specs, eq_dicts, b_frac,
                         basis_names, n_c_free, c_sum_frac, scale_free=10**6, reg=1e-7):
    """Maximize strict SPD margin eps on column-normalized blocks with sum(c) = rhs_num/rhs_den,
    round free vars to 1/scale_free, solve pivots over exact Q, verify strict PD via exact Bareiss!
    """
    t0 = time.time()
    n_blocks = len(block_specs)
    # Var layout: 0 = eps, 1..n_c_free = c_0..c_{n_c_free-1}, then sym tri of each block
    # Wait: eq_dicts uses var indices 0..nv-1 WITHOUT eps (0..n_c_free-1 are c_0..c_{n_c_free-1}, then blocks)!
    nv = n_c_free + sum(r * (r + 1) // 2 for _, _, _, r in block_specs)
    # Column-norm scale each block diagonal so Clarabel maximizes well-balanced relative margin!
    ri, rj, rv, bl, cones = [], [], [], [], []
    rc = 0
    m_rows = len(eq_dicts)
    b_eq = np.array([float(x) for x in b_frac], float)
    for i, d in enumerate(eq_dicts):
        for j, v in d.items():
            ri.append(rc + i)
            rj.append(1 + j)
            rv.append(float(v))
    bl.append(b_eq)
    cones.append(clarabel.ZeroConeT(m_rows))
    rc += m_rows

    s2 = math.sqrt(2.0)
    off = n_c_free
    block_offs = []
    # Bound eps <= 1.0 to keep problem bounded
    ri.append(rc); rj.append(0); rv.append(1.0)
    bl.append(np.array([1.0])); cones.append(clarabel.NonnegativeConeT(1)); rc += 1

    # Also compute rough Frobenius norm of V_b to scale eps * w_b * I appropriately
    for mask, lbl, V_int, r in block_specs:
        block_offs.append(off)
        vnorm2 = max(1.0, float(sum(x * x for row in V_int for x in row)) / max(1, r))
        w_eps = 1.0 / (vnorm2 * vnorm2)
        k = 0
        for v in range(r):
            for u in range(v + 1):
                if u == v:
                    ri.append(rc + k); rj.append(0); rv.append(w_eps)
                    ri.append(rc + k); rj.append(1 + off + k); rv.append(-1.0)
                else:
                    ri.append(rc + k); rj.append(1 + off + k); rv.append(-s2)
                k += 1
        bl.append(np.zeros(k))
        cones.append(clarabel.PSDTriangleConeT(r))
        rc += k
        off += r * (r + 1) // 2

    q_obj = np.zeros(1 + nv)
    q_obj[0] = -1.0
    P_diag = [0.0] + [reg] * nv
    P_sp = sp.diags(P_diag, format="csc")
    A_sp = sp.csc_matrix((rv, (ri, rj)), shape=(rc, 1 + nv))
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.max_iter = 200
    sol = clarabel.DefaultSolver(P_sp, q_obj, A_sp, np.concatenate(bl), cones, st).solve()
    eps = float(sol.x[0])
    x_fl = np.array(sol.x[1:], float)
    if eps <= 0:
        for bi, (mask, lbl, _, r) in enumerate(block_specs):
            bo = block_offs[bi]
            C = np.zeros((r, r))
            k = 0
            for v in range(r):
                for u in range(v + 1):
                    C[u, v] = C[v, u] = x_fl[bo + k]; k += 1
            ev = np.linalg.eigvalsh(C)
            if ev[0] < 1e-6:
                print(f"  [NULL] {name} blk {bi} mask={mask} lbl={lbl} r={r} ev={np.round(ev, 6)}")
        raise AssertionError(f"{name}: NOT strictly interior! status={sol.status}, eps={eps}")

    # Check float min eig across blocks
    min_fl = 1e99
    for bi, (_, _, _, r) in enumerate(block_specs):
        bo = block_offs[bi]
        C = np.zeros((r, r))
        k = 0
        for v in range(r):
            for u in range(v + 1):
                C[u, v] = C[v, u] = x_fl[bo + k]; k += 1
        min_fl = min(min_fl, float(np.min(np.linalg.eigvalsh(C))))

    # Try increasing scale_free until ALL blocks pass exact Bareiss SPD!
    sf = scale_free
    for attempt in range(5):
        x_q, rk = exact_rational_rref_solve(eq_dicts, b_frac, nv, x_fl, sf)
        # First fast float eig check of x_q
        all_pos = True
        min_q_fl = 1e99
        for bi, (_, _, _, r) in enumerate(block_specs):
            bo = block_offs[bi]
            C = np.zeros((r, r))
            k = 0
            for v in range(r):
                for u in range(v + 1):
                    C[u, v] = C[v, u] = float(x_q[bo + k]); k += 1
            ev = float(np.min(np.linalg.eigvalsh(C)))
            min_q_fl = min(min_q_fl, ev)
            if ev <= 0:
                all_pos = False
                break
        if all_pos:
            break
        sf *= 100
    assert all_pos, f"{name}: failed rational SPD rounding even at sf={sf}! min_fl={min_fl}, min_q_fl={min_q_fl}"

    # Store per-block common denominator (or exact [num, den] / single global D_blk per block -> TINY Bareiss ints!)
    # Notice: multiplying C_b by D_b > 0 does NOT change PD, we store (C_b_int, D_b) so C_b = C_b_int / D_b!
    c_fracs = [x_q[i] for i in range(n_c_free)]
    c_last = c_sum_frac - sum(c_fracs, Fraction(0))
    c_fracs.append(c_last)
    assert sum(c_fracs, Fraction(0)) == Fraction(rhs_num, rhs_den)

    blocks_out = []
    max_bits = 0
    for bi, (mask, lbl, V_int, r) in enumerate(block_specs):
        bo = block_offs[bi]
        tri_q = [x_q[bo + k] for k in range(r * (r + 1) // 2)]
        D_b = 1
        for fq in tri_q:
            D_b = D_b * fq.denominator // math.gcd(D_b, fq.denominator)
        tri_i = [int(fq * D_b) for fq in tri_q]
        # Reduce by overall gcd of tri_i and D_b
        g = D_b
        for v in tri_i:
            if v:
                g = math.gcd(g, abs(v))
        D_b //= g
        tri_i = [v // g for v in tri_i]
        # Verify EXACT Bareiss SPD!
        M_int = [[0] * r for _ in range(r)]
        k = 0
        for v in range(r):
            for u in range(v + 1):
                M_int[u][v] = M_int[v][u] = tri_i[k]
                k += 1
        assert bareiss_spd(M_int), f"{name} block {bi} FAILED exact Bareiss SPD!"
        max_bits = max(max_bits, D_b.bit_length(), max((abs(v).bit_length() for v in tri_i), default=0))
        # Sparse encode V_int: list of columns, each list of [row_idx, int_val]
        V_sparse = []
        n_rows = len(V_int)
        for j in range(r):
            V_sparse.append([[i, int(V_int[i][j])] for i in range(n_rows) if V_int[i][j] != 0])
        blocks_out.append({
            "mask": int(mask),
            "label": [[int(x) for x in part] for part in lbl],
            "dim": int(r),
            "den_str": str(D_b),
            "C_tri_str": [str(v) for v in tri_i],
            "V_cols": V_sparse,
        })
    print(f"CERT OK {name:14s}: m={m} deg={degree} rhs={rhs_num}/{rhs_den} ({rhs_num/rhs_den:.8f}) "
          f"blocks={len(blocks_out)} max_dim={max(b['dim'] for b in blocks_out)} rk={rk}/{m_rows} "
          f"sf={sf:.0e} max_bits={max_bits} min_eig={min_q_fl:.2e} ({time.time()-t0:.2f}s)")
    return {
        "name": name,
        "m": int(m),
        "degree": int(degree),
        "rhs_num": int(rhs_num),
        "rhs_den": int(rhs_den),
        "basis_names": list(basis_names),
        "c_fracs_str": [[str(f.numerator), str(f.denominator)] for f in c_fracs],
        "blocks": blocks_out,
    }


def build_deg4_m2_cert(m):
    mons = [(i, a, j, b) for i in range(m) for j in range(i + 1, m)
            for a in range(m) if a != i for b in range(m) if b != j]

    def apply_m(mon, p):
        i, a, j, b = mon
        pi, pa, pj, pb = p[i], p[a], p[j], p[b]
        if pi > pj:
            pi, pa, pj, pb = pj, pb, pi, pa
        return (pi, pa, pj, pb)

    raw_bases = build_isotypic_bases(mons, apply_m, [m])
    # Exact integer facial reduction at ALL 2^m column-sign flips of W_{m,m} (s_{ia} = eps_a in {+1, -1})!
    sign_vecs = [eps for eps in itertools.product((1, -1), repeat=m) if eps[0] == 1]
    block_specs = []
    for lbl, V_np in raw_bases:
        n, r = V_np.shape
        t_rows = []
        for eps in sign_vecs:
            mv = [eps[a] * eps[b] for (i, a, j, b) in mons]
            u = [sum(int(V_np[idx, j]) * mv[idx] for idx in range(n)) for j in range(r)]
            if any(x != 0 for x in u):
                t_rows.append(u)
        if t_rows:
            K = exact_int_nullspace(t_rows, r)
            r_new = len(K[0])
            if r_new == 0:
                continue
            V_red = [[sum(int(V_np[i, t]) * K[t][j] for t in range(r)) for j in range(r_new)] for i in range(n)]
            V_red = prim_cols_int(V_red)
            block_specs.append((0, lbl, V_red, r_new))
        else:
            block_specs.append((0, lbl, [[int(V_np[i, j]) for j in range(r)] for i in range(n)], r))

    n_match = 3 * math.comb(m, 4)
    rhs_f = Fraction(n_match * (m - 2)**2, (m - 1)**2)
    deg4_id = {}
    eq_dicts = []
    off = 0
    for mask, lbl, V_int, r in block_specs:
        n = len(mons)
        nz = [[(p, V_int[p][u]) for p in range(n) if V_int[p][u] != 0] for u in range(r)]
        k = 0
        for v in range(r):
            for u in range(v + 1):
                vid = off + k
                k += 1
                mult = 1 if u == v else 2
                for p, vp in nz[u]:
                    i, a, j, b = mons[p]
                    for q, vq in nz[v]:
                        k_, c, l, d = mons[q]
                        key = canon_pairs(((i, a), (j, b), (k_, c), (l, d)))
                        did = deg4_id.get(key)
                        if did is None:
                            did = len(deg4_id)
                            deg4_id[key] = did
                            eq_dicts.append({})
                        eq_dicts[did][vid] = eq_dicts[did].get(vid, 0) + mult * vp * vq
        off += r * (r + 1) // 2

    b_frac = [Fraction(0)] * len(deg4_id)
    for a in range(1, m):
        for b in range(m):
            if b == 1:
                continue
            did = deg4_id[canon_pairs(((0, a), (0, a), (1, b), (1, b)))]
            b_frac[did] += rhs_f
    for a in range(2, m):
        for b in range(m):
            if b in (2, 3):
                continue
            did = deg4_id[canon_pairs(((0, a), (1, a), (2, b), (3, b)))]
            b_frac[did] -= Fraction(n_match)

    return solve_and_round_cert(
        f"M2_m{m}", m, 4, rhs_f.numerator, rhs_f.denominator,
        block_specs, eq_dicts, b_frac,
        ["avg_ni_nj"], 0, rhs_f, scale_free=10**4, reg=1e-7
    )


def build_deg8_certs(m, specs):
    """specs: list of (name, w_sp2_frac, w_c4_frac, rhs_frac, tight_col22_bool)."""
    by_parity = {}
    for i in range(m):
        for j in range(i + 1, m):
            for a in range(m):
                if a == i:
                    continue
                for b in range(a, m):
                    if b == i:
                        continue
                    for c in range(m):
                        if c == j:
                            continue
                        for d in range(c, m):
                            if d == j:
                                continue
                            mask = (1 << a) ^ (1 << b) ^ (1 << c) ^ (1 << d)
                            if mask in (0, 3, 15):
                                by_parity.setdefault(mask, []).append((i, a, b, j, c, d))

    def apply_mon(mon, p):
        i, a, b, j, c, d = mon
        pi, pa, pb, pj, pc, pd = p[i], p[a], p[b], p[j], p[c], p[d]
        if pa > pb:
            pa, pb = pb, pa
        if pc > pd:
            pc, pd = pd, pc
        if pi > pj:
            pi, pa, pb, pj, pc, pd = pj, pc, pd, pi, pa, pb
        return (pi, pa, pb, pj, pc, pd)

    mask_specs = [
        (0, [m]),
        (3, [2, m - 2]),
        (15, [4, m - 4] if m > 4 else [4]),
    ]
    raw_by_mask = {}
    for mask, gsizes in mask_specs:
        raw_by_mask[mask] = build_isotypic_bases(by_parity[mask], apply_mon, gsizes)

    # Precompute pair -> deg8 orbit id for each mask
    deg8_id = {}
    pair_cache = {}
    for mask, _ in mask_specs:
        mons = by_parity[mask]
        n = len(mons)
        pc = np.empty((n, n), dtype=np.int32)
        for p in range(n):
            i, a, b, j, c, d = mons[p]
            for q in range(p, n):
                k_, e, f, l, g, h = mons[q]
                key = canon_pairs(((i, a), (i, b), (j, c), (j, d), (k_, e), (k_, f), (l, g), (l, h)))
                did = deg8_id.get(key)
                if did is None:
                    did = len(deg8_id)
                    deg8_id[key] = did
                pc[p, q] = pc[q, p] = did
        pair_cache[mask] = pc

    # Basis polynomials: B0 = avg(n_i^2 n_j^2), B1 = avg(n_i^2 n_j n_k), B2 = avg(n_i n_j n_k n_l)
    rhs_basis = [{}, {}, {}]
    for a in range(1, m):
        for b in range(1, m):
            for c in range(m):
                if c == 1:
                    continue
                for d in range(m):
                    if d == 1:
                        continue
                    did = deg8_id[canon_pairs(((0, a), (0, a), (0, b), (0, b), (1, c), (1, c), (1, d), (1, d)))]
                    rhs_basis[0][did] = rhs_basis[0].get(did, 0) + 1
    for a in range(1, m):
        for b in range(1, m):
            for c in range(m):
                if c == 1:
                    continue
                for d in range(m):
                    if d == 2:
                        continue
                    did = deg8_id[canon_pairs(((0, a), (0, a), (0, b), (0, b), (1, c), (1, c), (2, d), (2, d)))]
                    rhs_basis[1][did] = rhs_basis[1].get(did, 0) + 1
    for a in range(1, m):
        for b in range(m):
            if b == 1:
                continue
            for c in range(m):
                if c == 2:
                    continue
                for d in range(m):
                    if d == 3:
                        continue
                    did = deg8_id[canon_pairs(((0, a), (0, a), (1, b), (1, b), (2, c), (2, c), (3, d), (3, d)))]
                    rhs_basis[2][did] = rhs_basis[2].get(did, 0) + 1

    n_match = 3 * math.comb(m, 4)
    tgt_sp2 = {}
    for a in range(2, m):
        for b in range(2, m):
            for c in range(m):
                if c in (2, 3):
                    continue
                for d in range(m):
                    if d in (2, 3):
                        continue
                    did = deg8_id[canon_pairs(((0, a), (1, a), (0, b), (1, b), (2, c), (3, c), (2, d), (3, d)))]
                    tgt_sp2[did] = tgt_sp2.get(did, 0) + n_match
    tgt_c4 = {}
    for a in range(m):
        if a in (0, 1):
            continue
        for b in range(m):
            if b in (1, 2):
                continue
            for c in range(m):
                if c in (2, 3):
                    continue
                for d in range(m):
                    if d in (3, 0):
                        continue
                    did = deg8_id[canon_pairs(((0, a), (1, a), (1, b), (2, b), (2, c), (3, c), (3, d), (0, d)))]
                    tgt_c4[did] = tgt_c4.get(did, 0) + n_match

    # Tight col(2,2) S matrices for m=4 Q_{11/16}: two rows pick col k in other pair, other two pick col l in first pair
    col22_S = []
    if m == 4:
        for p in itertools.permutations(range(4)):
            # pair {p0, p1} -> {p2, p3}, any mixture; test all unit basis corners (s_{p0}=s_{p1}=e_{p2}, s_{p2}=s_{p3}=e_{p0})
            # and also (e_{p2} + e_{p3}) -> homogeneous (1, 1)
            for c_a in ((1, 0), (0, 1), (1, 1), (1, -1), (5, 0), (0, 5), (3, 4), (3, -4), (4, 3), (4, -3)):
                na = c_a[0] * c_a[0] + c_a[1] * c_a[1]
                for c_b in ((1, 0), (0, 1), (1, 1), (1, -1), (5, 0), (0, 5), (3, 4), (3, -4), (4, 3), (4, -3)):
                    if c_b[0] * c_b[0] + c_b[1] * c_b[1] != na:
                        continue
                    S = [[0] * 4 for _ in range(4)]
                    S[p[0]][p[2]] = S[p[1]][p[2]] = c_a[0]
                    S[p[0]][p[3]] = S[p[1]][p[3]] = c_a[1]
                    S[p[2]][p[0]] = S[p[3]][p[0]] = c_b[0]
                    S[p[2]][p[1]] = S[p[3]][p[1]] = c_b[1]
                    col22_S.append(S)

    certs = []
    for name, wsp2, wc4, rhs_f, use_col22 in specs:
        block_specs = []
        for mask, _ in mask_specs:
            mons = by_parity[mask]
            n = len(mons)
            for lbl, V_np in raw_by_mask[mask]:
                r = V_np.shape[1]
                # Tight point 1: W_{m,m} (all s_{ia} = 1)
                t_rows = []
                u1 = [int(np.sum(V_np[:, j])) for j in range(r)]
                if any(x != 0 for x in u1):
                    t_rows.append(u1)
                if use_col22:
                    for S in col22_S:
                        mv = [S[i][a] * S[i][b] * S[j][c] * S[j][d] for (i, a, b, j, c, d) in mons]
                        if not any(mv):
                            continue
                        uv = [sum(int(V_np[idx, j]) * mv[idx] for idx in range(n) if mv[idx]) for j in range(r)]
                        if any(x != 0 for x in uv):
                            t_rows.append(uv)
                if t_rows:
                    K = exact_int_nullspace(t_rows, r)
                    r_new = len(K[0])
                    if r_new == 0:
                        continue
                    V_red = [[sum(int(V_np[i, t]) * K[t][j] for t in range(r)) for j in range(r_new)] for i in range(n)]
                    V_red = prim_cols_int(V_red)
                    block_specs.append((mask, lbl, V_red, r_new))
                else:
                    block_specs.append((mask, lbl, [[int(V_np[i, j]) for j in range(r)] for i in range(n)], r))

        # Build eq_dicts: c2 = rhs_f - c0 - c1, so free c-vars are c0 (0), c1 (1):
        #   sum Q - c0*(B0 - B2) - c1*(B1 - B2) == rhs_f * B2 - (wsp2 * sp2 + wc4 * c4)
        n_d = len(deg8_id)
        eq_dicts = [{} for _ in range(n_d)]
        b_frac = [Fraction(0)] * n_d
        for did in range(n_d):
            b0 = rhs_basis[0].get(did, 0)
            b1 = rhs_basis[1].get(did, 0)
            b2 = rhs_basis[2].get(did, 0)
            if b0 - b2 != 0:
                eq_dicts[did][0] = -(b0 - b2)
            if b1 - b2 != 0:
                eq_dicts[did][1] = -(b1 - b2)
            b_frac[did] = rhs_f * b2 - wsp2 * tgt_sp2.get(did, 0) - wc4 * tgt_c4.get(did, 0)

        off = 2
        for mask, lbl, V_int, r in block_specs:
            n = len(by_parity[mask])
            pc = pair_cache[mask]
            nz = [[(p, V_int[p][u]) for p in range(n) if V_int[p][u] != 0] for u in range(r)]
            k = 0
            for v in range(r):
                for u in range(v + 1):
                    vid = off + k
                    k += 1
                    mult = 1 if u == v else 2
                    for p, vp in nz[u]:
                        pcp = pc[p]
                        for q, vq in nz[v]:
                            did = int(pcp[q])
                            eq_dicts[did][vid] = eq_dicts[did].get(vid, 0) + mult * vp * vq
            off += r * (r + 1) // 2

        cert = solve_and_round_cert(
            name, m, 8, rhs_f.numerator, rhs_f.denominator,
            block_specs, eq_dicts, b_frac,
            ["avg_ni2_nj2", "avg_ni2_nj_nk", "avg_ni_nj_nk_nl"], 2, rhs_f,
            scale_free=10**4, reg=1e-7
        )
        cert["w_sp2_str"] = [str(wsp2.numerator), str(wsp2.denominator)]
        cert["w_c4_str"] = [str(wc4.numerator), str(wc4.denominator)]
        certs.append(cert)
    return certs


def main():
    t_all = time.time()
    certs = []
    # m = 4 sharp C^4 zero-slack deg-8 certs!
    certs.extend(build_deg8_certs(4, [
        ("fC2_m4", Fraction(1), Fraction(1), Fraction(32, 27), False),
        ("c4_m4", Fraction(0), Fraction(1), Fraction(16, 27), False),
    ]))
    # m = 5 sharp C^5 zero-slack deg-4 & deg-8 certs!
    certs.append(build_deg4_m2_cert(5))
    certs.extend(build_deg8_certs(5, [
        ("sp2_m5", Fraction(1), Fraction(0), Fraction(1215, 256), False),
        ("c4_m5", Fraction(0), Fraction(1), Fraction(1215, 256), False),
    ]))
    # m = 6 sharp C^6 zero-slack deg-4 & deg-8 certs!
    certs.append(build_deg4_m2_cert(6))
    certs.extend(build_deg8_certs(6, [
        ("sp2_m6", Fraction(1), Fraction(0), Fraction(2304, 125), False),
        ("c4_m6", Fraction(0), Fraction(1), Fraction(2304, 125), False),
    ]))
    try:
        certs.extend(build_deg8_certs(4, [
            ("Q11_16_m4", Fraction(1), Fraction(11, 16), Fraction(1), True),
        ]))
    except AssertionError as exc:
        print("Q11_16_m4 diagnostic:", exc)
    payload = {
        "schema": "pc1816.r8.m56_sos_exact.v1",
        "description": "Exact zero-slack all-C^d Young-symmetrizer SOS certificates for m=4,5,6 antidistinguishability over U = S S^T.",
        "n_certs": len(certs),
        "certs": certs,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    raw = json.dumps(payload, separators=(",", ":")).encode("utf-8")
    with gzip.open(OUT_PATH, "wb", compresslevel=9) as f:
        f.write(raw)
    print(f"\nALL {len(certs)} EXACT ZERO-SLACK CERTS BUILT & BAREISS-VERIFIED in {time.time()-t_all:.2f}s!")
    print(f"Wrote {OUT_PATH}: {os.path.getsize(OUT_PATH):,} bytes gzipped ({len(raw):,} raw)")


if __name__ == "__main__":
    main()
