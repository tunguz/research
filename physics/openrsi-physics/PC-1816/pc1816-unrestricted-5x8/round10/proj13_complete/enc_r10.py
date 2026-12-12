#!/usr/bin/env python3
"""Deterministic CNF encoders and canonical E-matrix enumerators for PC-1816 Round 10.

All functions are pure Python stdlib (no floats) and mirror the exact canonical
ordering and clause generation independently replayed by verify_proj13_complete_r10.py.
"""
import itertools


def enum_k22_d_matrices(m, n, d):
    """Exact canonical list of A-A-disjoint K_{2,2}-free E in {0,1,3}^{m x n}
    with exactly d identical basis pairs (B_i = A_i for i < d, E[i][i] = 3),
    and (n - d) non-identical Bob columns (entries in {0, 1}, column weight <= 3,
    no two non-identical columns both having 1 in the same two rows),
    modulo (S_d x S_{m-d}) on rows and S_{n-d} on non-identical columns.

    Returns list of dicts: {"idx", "d", "S_AB", "non_cols", "E"}.
    """
    n_non = n - d
    perms_d = list(itertools.permutations(range(d)))
    perms_r = list(itertools.permutations(range(d, m)))
    perms = [p1 + p2 for p1 in perms_d for p2 in perms_r]

    def canon(cols):
        return min(
            tuple(sorted(tuple(sorted(p[x] for x in c)) for c in cols))
            for p in perms
        )

    all_tris = list(itertools.combinations(range(m), 3))
    all_edges = list(itertools.combinations(range(m), 2))
    tri_p = set()

    def bt_t(idx, ue, ch):
        c = canon(ch)
        if c in tri_p:
            return
        tri_p.add(c)
        if len(ch) == n_non:
            return
        for i in range(idx, len(all_tris)):
            t = all_tris[i]
            te = {(t[0], t[1]), (t[0], t[2]), (t[1], t[2])}
            if not (ue & te):
                bt_t(i + 1, ue | te, ch + (t,))

    bt_t(0, set(), ())

    w23 = set()
    for tp in sorted(tri_p):
        ue = {e for t in tp for e in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2]))}
        re = [e for e in all_edges if e not in ue]
        ma = n_non - len(tp)

        def bt_e(idx, cur):
            c = canon(tp + cur)
            if c in w23:
                return
            w23.add(c)
            if len(cur) == ma:
                return
            for i in range(idx, len(re)):
                bt_e(i + 1, cur + (re[i],))

        bt_e(0, ())

    opts = [()] + [(x,) for x in range(m)]
    out = []
    for p in sorted(w23):
        rem = n_non - len(p)
        stab = [
            pm for pm in perms
            if tuple(sorted(tuple(sorted(pm[x] for x in c)) for c in p)) == p
        ]
        seen = set()
        for tail in itertools.combinations_with_replacement(opts, rem):
            best = min(
                tuple(sorted(tuple(pm[x] for x in c) for c in tail))
                for pm in stab
            )
            if best not in seen:
                seen.add(best)
                non_cols = list(p) + list(best)
                E = [[0] * n for _ in range(m)]
                for i in range(d):
                    E[i][i] = 3
                for j, col in enumerate(non_cols):
                    for x in col:
                        E[x][d + j] = 1
                sab = 3 * d + sum(len(col) for col in non_cols)
                out.append({
                    "idx": len(out),
                    "d": d,
                    "S_AB": sab,
                    "non_cols": [list(col) for col in non_cols],
                    "E": E,
                })
    return out


def a0star_partitions(n_bob=8):
    """All canonical partitions (c0, c1, c2) with c0 >= c1 >= c2 >= 0, sum == n_bob."""
    parts = []
    for c0 in range(n_bob, -1, -1):
        for c1 in range(min(c0, n_bob - c0), -1, -1):
            c2 = n_bob - c0 - c1
            if c2 <= c1:
                parts.append((c0, c1, c2))
    return parts


def build_a0star_cnf(n_bob, part, allow_a0_shared=True, add_symbreak=True):
    """Exact unconditional CNF for 5 x n_bob A_0-star projective game at |Phi_3>.

    Hypotheses ONLY:
      - A_0 shares 1 ray with every distinct Bob basis B_0..B_{n_bob-1} (partition `part`).
      - A_1..A_4 share 0 rays with every B_0..B_{n_bob-1} (E[x,y] = 0 for x=1..4).
      - NO assumption on A_1..A_4 ray sharing or B-B ray sharing outside A_0!

    Axioms:
      1. Link Z[x,a,y,0] <-> AA0[x,a,p_y] since B_y[0] = A_0[p_y].
      2. Unitary 2-zero rule on (A_x, A_0) (allowing A_x to share A_0[p*] when c_{p*} == 0).
      3. Unitary 2-zero rule on (A_x, B_y): <= 1 zero per (x, y) block.
      4. Exact A_0[p]^perp plane lemma: for each (x in 1..4, a in 0..2, p in 0..2),
         at most one (y in group p, b in {1, 2}) has Z[x, a, y, b] = True.
      5. All 243 Alice words w in {0,1,2}^5 killed by some B_y.
      6. Sound Aut(S) lex-leader symmetry breaking on Z (first 60 differing pairs).
    """
    c0, c1, c2 = part
    assert c0 + c1 + c2 == n_bob and c0 >= c1 >= c2 >= 0
    p_of_y = [0] * c0 + [1] * c1 + [2] * c2
    nv = 0
    Z = {}
    for x in range(1, 5):
        for a in range(3):
            for y in range(n_bob):
                for b in range(3):
                    nv += 1
                    Z[(x, a, y, b)] = nv
    AA0 = {}
    for x in range(1, 5):
        for a in range(3):
            for p in range(3):
                nv += 1
                AA0[(x, a, p)] = nv
    cls = []
    # 1. Link Z[x,a,y,0] <-> AA0[x,a,p_y]
    for x in range(1, 5):
        for a in range(3):
            for y in range(n_bob):
                p = p_of_y[y]
                cls.append([-Z[(x, a, y, 0)], AA0[(x, a, p)]])
                cls.append([Z[(x, a, y, 0)], -AA0[(x, a, p)]])
    # 2. (A_x, A_0) unitary 2-zero rule
    zero_ps = [p for p in range(3) if part[p] == 0]
    for x in range(1, 5):
        if allow_a0_shared and zero_ps:
            sh_vars = []
            for a0 in range(3):
                for ps in zero_ps:
                    nv += 1
                    sv = nv
                    sh_vars.append(sv)
                    for a in range(3):
                        for p in range(3):
                            is_z = (a == a0) and (p != ps)
                            cls.append([-sv, AA0[(x, a, p)] if is_z else -AA0[(x, a, p)]])
            lits = [AA0[(x, a, p)] for a in range(3) for p in range(3)]
            for i in range(9):
                for j in range(i + 1, 9):
                    cls.append(sh_vars + [-lits[i], -lits[j]])
        else:
            lits = [AA0[(x, a, p)] for a in range(3) for p in range(3)]
            for i in range(9):
                for j in range(i + 1, 9):
                    cls.append([-lits[i], -lits[j]])
    # 3. <= 1 zero per (x, y) block
    for x in range(1, 5):
        for y in range(n_bob):
            lits = [Z[(x, a, y, b)] for a in range(3) for b in range(3)]
            for i in range(9):
                for j in range(i + 1, 9):
                    cls.append([-lits[i], -lits[j]])
    # 4. Exact A_0[p]^perp plane lemma
    for x in range(1, 5):
        for a in range(3):
            for p in range(3):
                ys = [y for y in range(n_bob) if p_of_y[y] == p]
                glits = [Z[(x, a, y, b)] for y in ys for b in (1, 2)]
                for i in range(len(glits)):
                    for j in range(i + 1, len(glits)):
                        cls.append([-glits[i], -glits[j]])
    # 5. All 243 Alice words
    for w in itertools.product(range(3), repeat=5):
        w0 = w[0]
        ks = []
        for y in range(n_bob):
            p = p_of_y[y]
            nv += 1
            ky = nv
            ks.append(ky)
            if w0 == p:
                cls.append([-ky] + [Z[(x, w[x], y, 0)] for x in range(1, 5)])
            else:
                cls.append([-ky] + [Z[(x, w[x], y, 1)] for x in range(1, 5)])
                cls.append([-ky] + [Z[(x, w[x], y, 2)] for x in range(1, 5)])
        cls.append(ks)
    # 6. Aut(S) lex-leader symmetry breaking on Z
    if add_symbreak:
        def add_lex_gen(perm_fn):
            nonlocal nv
            pairs = []
            for y in range(n_bob):
                for b in range(3):
                    for x in range(1, 5):
                        for a in range(3):
                            u = Z[(x, a, y, b)]
                            v = Z[perm_fn(x, a, y, b)]
                            if u != v:
                                pairs.append((u, v))
            if not pairs:
                return
            pairs = pairs[:60]
            prev_eq = None
            for idx, (u, v) in enumerate(pairs):
                cls.append([-u, v] if prev_eq is None else [-prev_eq, -u, v])
                if idx + 1 < len(pairs):
                    nv += 1
                    ne = nv
                    if prev_eq is None:
                        cls.append([-u, -v, ne])
                        cls.append([u, v, ne])
                    else:
                        cls.append([-prev_eq, -u, -v, ne])
                        cls.append([-prev_eq, u, v, ne])
                    prev_eq = ne

        for x0 in range(1, 4):
            add_lex_gen(lambda x, a, y, b, x0=x0: (
                x0 + 1 if x == x0 else (x0 if x == x0 + 1 else x), a, y, b
            ))
        for x0 in range(1, 5):
            for a0 in (0, 1):
                add_lex_gen(lambda x, a, y, b, x0=x0, a0=a0: (
                    x,
                    (a0 + 1 if a == a0 else (a0 if a == a0 + 1 else a)) if x == x0 else a,
                    y, b
                ))
        off = 0
        for gsize in (c0, c1, c2):
            for i in range(gsize - 1):
                y0 = off + i
                add_lex_gen(lambda x, a, y, b, y0=y0: (
                    x, a, y0 + 1 if y == y0 else (y0 if y == y0 + 1 else y), b
                ))
            off += gsize
        if c0 == c1 and c0 > 0:
            add_lex_gen(lambda x, a, y, b, c0=c0: (
                x, a, y + c0 if y < c0 else (y - c0 if y < 2 * c0 else y), b
            ))
        if c1 == c2 and c1 > 0:
            add_lex_gen(lambda x, a, y, b, c0=c0, c1=c1: (
                x, a,
                y + c1 if c0 <= y < c0 + c1 else (y - c1 if c0 + c1 <= y < n_bob else y),
                b
            ))
        for y0 in range(n_bob):
            add_lex_gen(lambda x, a, y, b, y0=y0: (
                x, a, y, (3 - b if b in (1, 2) else b) if y == y0 else b
            ))
    return {
        "nv": nv,
        "cls": cls,
        "Z": Z,
        "AA0": AA0,
        "p_of_y": p_of_y,
        "part": tuple(part),
        "n_bob": n_bob,
    }


def build_ematrix_cnf(m, n, d, E_mat, add_symbreak=True, lex_limit=80):
    """Exact CNF for A-A-disjoint projective m x n game with fixed K_{2,2}-free E_mat in {0,1,3}^{m x n}.

    Allows ALL ray assignments a_{x,y} in {0,1,2} AND ARBITRARY B-B sharing outside A!
    Axioms:
      1. <= 1 AA edge per pair (x1 < x2) and C_4-free on the 3m pairwise-distinct Alice rays.
      2. Identical blocks E[x,y] == 3 (y == x < d): Z[x,a,y,b] = (a != b) and Z[x2,a2,y,b] <-> AA(x2,a2,x,b).
      3. Disjoint blocks E[x,y] == 0: <= 1 zero per (x, y).
      4. Single-shared blocks E[x,y] == 1: exact one-hot S[x,a0,y,b_fix], 4-zero pattern, AA transitivity,
         and mutual orthogonality of distinct shared Alice rays within the same Bob basis B_y.
      5. Universal A_x[a0]^perp plane lemma (whenever two distinct Bob bases both contain A_x[a0],
         no A_{x2}[a2] (x2 != x) is orthogonal to a non-shared ray of both).
      6. C_4-free between every Alice ray (x,a) and every distinct Bob ray (y,b).
      7. Sound Aut(E) x S_3^m x S_private lex-leader symmetry breaking on (S_flat, AA, Z_nonident).
      8. All 3^m Alice words killed by at least one Bob basis.
    """
    nv = 0
    Z = {}
    for x in range(m):
        for a in range(3):
            for y in range(n):
                for b in range(3):
                    nv += 1
                    Z[(x, a, y, b)] = nv
    S = {}
    for x in range(m):
        for y in range(n):
            if E_mat[x][y] == 1:
                for a in range(3):
                    for b in range(3):
                        nv += 1
                        S[(x, a, y, b)] = nv
    AA = {}
    for x1 in range(m):
        for x2 in range(x1 + 1, m):
            for a1 in range(3):
                for a2 in range(3):
                    nv += 1
                    AA[(x1, a1, x2, a2)] = nv

    def get_AA(x1, a1, x2, a2):
        return AA[(x1, a1, x2, a2)] if x1 < x2 else AA[(x2, a2, x1, a1)]

    cls = []
    # 1a. <= 1 AA edge per (x1 < x2)
    for x1 in range(m):
        for x2 in range(x1 + 1, m):
            lits = [AA[(x1, a1, x2, a2)] for a1 in range(3) for a2 in range(3)]
            for i in range(9):
                for j in range(i + 1, 9):
                    cls.append([-lits[i], -lits[j]])
    # 1b. C_4-free on the 3m Alice rays
    arays = [(x, a) for x in range(m) for a in range(3)]
    for i in range(len(arays)):
        x1, a1 = arays[i]
        for j in range(i + 1, len(arays)):
            x2, a2 = arays[j]
            cw = []
            for k in range(len(arays)):
                if k == i or k == j:
                    continue
                x3, a3 = arays[k]
                e1 = True if x3 == x1 else get_AA(x1, a1, x3, a3)
                e2 = True if x3 == x2 else get_AA(x2, a2, x3, a3)
                cw.append((e1, e2))
            for p in range(len(cw)):
                for q in range(p + 1, len(cw)):
                    cls.append([
                        -v for v in (cw[p][0], cw[p][1], cw[q][0], cw[q][1])
                        if v is not True
                    ])
    # 2-4. Block axioms
    ones_by_y = {}
    for y in range(n):
        ones_x = [x for x in range(m) if E_mat[x][y] == 1]
        ones_by_y[y] = ones_x
        for x in range(m):
            e = E_mat[x][y]
            if e == 3:
                for a in range(3):
                    for b in range(3):
                        cls.append([Z[(x, a, y, b)] if a != b else -Z[(x, a, y, b)]])
                for x2 in range(m):
                    if x2 == x:
                        continue
                    for a2 in range(3):
                        for b in range(3):
                            aa_v = get_AA(x2, a2, x, b)
                            cls.append([-Z[(x2, a2, y, b)], aa_v])
                            cls.append([Z[(x2, a2, y, b)], -aa_v])
            elif e == 0:
                lits = [Z[(x, a, y, b)] for a in range(3) for b in range(3)]
                for i in range(9):
                    for j in range(i + 1, 9):
                        cls.append([-lits[i], -lits[j]])
            elif e == 1:
                b_fix = ones_x.index(x)
                for a in range(3):
                    for b in range(3):
                        if b != b_fix:
                            cls.append([-S[(x, a, y, b)]])
                opts = [S[(x, a0, y, b_fix)] for a0 in range(3)]
                cls.append(opts)
                for i in range(3):
                    for j in range(i + 1, 3):
                        cls.append([-opts[i], -opts[j]])
                for a0 in range(3):
                    sv = S[(x, a0, y, b_fix)]
                    for a in range(3):
                        for b in range(3):
                            is_z = (a == a0) ^ (b == b_fix)
                            cls.append([-sv, Z[(x, a, y, b)] if is_z else -Z[(x, a, y, b)]])
                    for x2 in range(m):
                        if x2 == x:
                            continue
                        for a2 in range(3):
                            aa_v = get_AA(x2, a2, x, a0)
                            cls.append([-sv, -Z[(x2, a2, y, b_fix)], aa_v])
                            cls.append([-sv, Z[(x2, a2, y, b_fix)], -aa_v])
        for i in range(len(ones_x)):
            x1 = ones_x[i]
            for j in range(i + 1, len(ones_x)):
                x2 = ones_x[j]
                for a1 in range(3):
                    for a2 in range(3):
                        cls.append([-S[(x1, a1, y, i)], -S[(x2, a2, y, j)], get_AA(x1, a1, x2, a2)])
    # 5. Universal A_x[a0]^perp plane lemma
    for x in range(m):
        sh_y = [y for y in range(d, n) if E_mat[x][y] == 1]
        for a0 in range(3):
            if x < d:
                for y2 in sh_y:
                    b2 = ones_by_y[y2].index(x)
                    sv2 = S[(x, a0, y2, b2)]
                    for b1p in range(3):
                        if b1p == a0:
                            continue
                        for b2p in range(3):
                            if b2p == b2:
                                continue
                            for x2 in range(m):
                                if x2 == x:
                                    continue
                                for a2 in range(3):
                                    cls.append([-sv2, -get_AA(x2, a2, x, b1p), -Z[(x2, a2, y2, b2p)]])
            for i in range(len(sh_y)):
                y1 = sh_y[i]
                b1 = ones_by_y[y1].index(x)
                sv1 = S[(x, a0, y1, b1)]
                for j in range(i + 1, len(sh_y)):
                    y2 = sh_y[j]
                    b2 = ones_by_y[y2].index(x)
                    sv2 = S[(x, a0, y2, b2)]
                    for b1p in range(3):
                        if b1p == b1:
                            continue
                        for b2p in range(3):
                            if b2p == b2:
                                continue
                            for x2 in range(m):
                                if x2 == x:
                                    continue
                                for a2 in range(3):
                                    cls.append([-sv1, -sv2, -Z[(x2, a2, y1, b1p)], -Z[(x2, a2, y2, b2p)]])
    # 6. C_4-free between (x, a) and (y, b) != (x, a) for y >= d
    for x in range(m):
        for a in range(3):
            for y in range(d, n):
                for b in range(3):
                    guard = [S[(x, a, y, b)]] if E_mat[x][y] == 1 else []
                    w_list = [(xw, aw) for xw in range(m) for aw in range(3) if (xw, aw) != (x, a)]
                    for p in range(len(w_list)):
                        x1, a1 = w_list[p]
                        e1 = True if x1 == x else get_AA(x, a, x1, a1)
                        z1 = Z[(x1, a1, y, b)]
                        for q in range(p + 1, len(w_list)):
                            x2, a2 = w_list[q]
                            e2 = True if x2 == x else get_AA(x, a, x2, a2)
                            z2 = Z[(x2, a2, y, b)]
                            c = [-z1, -z2] + guard
                            if e1 is not True:
                                c.append(-e1)
                            if e2 is not True:
                                c.append(-e2)
                            cls.append(c)
    # 7. Sound Aut(E) x S_3^m x S_private lex-leader on (S_flat, AA, Z_nonident)
    if add_symbreak:
        order_keys = (
            [("S", x, a, y, ones_by_y[y].index(x))
             for y in range(d, n) for x in ones_by_y[y] for a in range(3)]
            + [("AA", x1, a1, x2, a2)
               for x1 in range(m) for x2 in range(x1 + 1, m)
               for a1 in range(3) for a2 in range(3)]
            + [("Z", x, a, y, b)
               for y in range(d, n) for x in range(m)
               for a in range(3) for b in range(3)]
        )

        def key_to_var(k):
            if k[0] == "S":
                return S[(k[1], k[2], k[3], k[4])]
            if k[0] == "AA":
                return get_AA(k[1], k[2], k[3], k[4])
            return Z[(k[1], k[2], k[3], k[4])]

        def add_lex_gen(map_key):
            nonlocal nv
            pairs = []
            for k in order_keys:
                u = key_to_var(k)
                v = key_to_var(map_key(k))
                if u != v:
                    pairs.append((u, v))
            if not pairs:
                return
            if lex_limit is not None:
                pairs = pairs[:lex_limit]
            prev_eq = None
            for idx, (u, v) in enumerate(pairs):
                cls.append([-u, v] if prev_eq is None else [-prev_eq, -u, v])
                if idx + 1 < len(pairs):
                    nv += 1
                    ne = nv
                    if prev_eq is None:
                        cls.append([-u, -v, ne])
                        cls.append([u, v, ne])
                    else:
                        cls.append([-prev_eq, -u, -v, ne])
                        cls.append([-prev_eq, u, v, ne])
                    prev_eq = ne

        # S_3 on each Alice basis x0
        for x0 in range(m):
            for a0 in (0, 1):
                def mk1(k, x0=x0, a0=a0):
                    def sw(x, a):
                        return (a0 + 1 if a == a0 else (a0 if a == a0 + 1 else a)) if x == x0 else a
                    if k[0] == "S":
                        return ("S", k[1], sw(k[1], k[2]), k[3], k[4])
                    if k[0] == "AA":
                        return ("AA", k[1], sw(k[1], k[2]), k[3], sw(k[3], k[4]))
                    return ("Z", k[1], sw(k[1], k[2]), k[3], k[4])
                add_lex_gen(mk1)
        # Private Bob-slot swaps on y >= d
        for y0 in range(d, n):
            st = len(ones_by_y[y0])
            for b0 in range(st, 2):
                def mk2(k, y0=y0, b0=b0):
                    if k[0] == "Z" and k[3] == y0:
                        b = k[4]
                        nb = b0 + 1 if b == b0 else (b0 if b == b0 + 1 else b)
                        return ("Z", k[1], k[2], k[3], nb)
                    return k
                add_lex_gen(mk2)
        # Identical-profile row swaps within {0..d-1} and {d..m-1}
        for grp in (range(d), range(d, m)):
            gl = list(grp)
            for i in range(len(gl)):
                for j in range(i + 1, len(gl)):
                    x1, x2 = gl[i], gl[j]
                    if all(E_mat[x1][y] == E_mat[x2][y] for y in range(d, n)):
                        bswap = {
                            y: (ones_by_y[y].index(x1), ones_by_y[y].index(x2))
                            for y in range(d, n) if E_mat[x1][y] == 1
                        }

                        def mk3(k, x1=x1, x2=x2, bswap=bswap):
                            def rx(x):
                                return x2 if x == x1 else (x1 if x == x2 else x)
                            if k[0] == "S":
                                x, a, y, b = k[1], k[2], k[3], k[4]
                                if y in bswap:
                                    i1, i2 = bswap[y]
                                    b = i2 if b == i1 else (i1 if b == i2 else b)
                                return ("S", rx(x), a, y, b)
                            if k[0] == "AA":
                                return ("AA", rx(k[1]), k[2], rx(k[3]), k[4])
                            x, a, y, b = k[1], k[2], k[3], k[4]
                            if y in bswap:
                                i1, i2 = bswap[y]
                                b = i2 if b == i1 else (i1 if b == i2 else b)
                            return ("Z", rx(x), a, y, b)
                        add_lex_gen(mk3)
        # Identical-column swaps within {d..n-1}
        for y1 in range(d, n):
            for y2 in range(y1 + 1, n):
                if all(E_mat[x][y1] == E_mat[x][y2] for x in range(m)):
                    def mk4(k, y1=y1, y2=y2):
                        if k[0] == "S":
                            y = k[3]
                            return ("S", k[1], k[2], y2 if y == y1 else (y1 if y == y2 else y), k[4])
                        if k[0] == "Z":
                            y = k[3]
                            return ("Z", k[1], k[2], y2 if y == y1 else (y1 if y == y2 else y), k[4])
                        return k
                    add_lex_gen(mk4)
    # 8. All 3^m Alice words
    for w in itertools.product(range(3), repeat=m):
        ks = []
        for y in range(n):
            nv += 1
            ky = nv
            ks.append(ky)
            for b in range(3):
                cls.append([-ky] + [Z[(x, w[x], y, b)] for x in range(m)])
        cls.append(ks)

    # Fixed slot graph V_slots(E): 0..3m-1 = Alice rays, 3m..3m+P-1 = non-shared Bob slots (y >= d, b >= len(ones_by_y[y]))
    priv_slot = {}
    nxt = 3 * m
    for y in range(d, n):
        st = len(ones_by_y[y])
        for b in range(st, 3):
            priv_slot[(y, b)] = nxt
            nxt += 1
    return {
        "nv": nv,
        "cls": cls,
        "Z": Z,
        "S": S,
        "AA": AA,
        "ones_by_y": ones_by_y,
        "priv_slot": priv_slot,
        "n_slots": nxt,
        "m": m,
        "n": n,
        "d": d,
        "E_mat": E_mat,
    }
