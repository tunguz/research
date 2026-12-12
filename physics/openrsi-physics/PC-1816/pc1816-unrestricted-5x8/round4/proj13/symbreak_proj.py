#!/usr/bin/env python3
"""Sound SAT encoding and lex-leader symmetry breaking for projective-both-sides
two-qutrit pseudo-telepathy games at the maximally entangled state |Phi_3>.

Symmetry group G_sym = S_m x S_n x (S_3)^(m+n):
  - permutes Alice bases {0..m-1},
  - permutes Bob bases {m..m+n-1},
  - permutes the 3 outcomes inside each basis independently.

Every ground-truth axiom and every C^3-realizability obstruction is invariant under G_sym.
For any fixed total ordering `xs` of slot-pair literals, every G_sym-orbit of satisfying
assignments contains a lexicographically minimum element `x*` (False < True), which
simultaneously satisfies `xs <=_lex sigma(xs)` for EVERY `sigma in G_sym`.

Ordering choice:
  1. -E(A_x[i], B_y[j])  for (x, i, y, j) lexicographically  (puts -E(0, 3m) FIRST!)
  2. -E(A_x[i], A_{x'}[j]) for x < x'
  3. -E(B_y[i], B_{y'}[j]) for y < y'
  4. -O(A_x[i], B_y[j])  for (x, i, y, j)
  5. -O(A_x[i], A_{x'}[j]) for x < x'
  6. -O(B_y[i], B_{y'}[j]) for y < y'

Because xs[0] = -E(0, 3m), any assignment possessing AT LEAST ONE shared ray between
Alice and Bob has a global G_sym lex-min satisfying E(0, 3m) = True.
  - For 5x8 (and 5x9 Cabello control): README sec. 2.3 proves that at least one Bob basis
    must share a ray with an Alice basis (a no-shared-ray Bob basis excludes at most
    3^(5-sum n) prod (3^{n_j}-2^{n_j}) <= 25 words, and 8*25 = 200 < 243; re-proved here
    in `verify_shared_ray_necessity_5x8()`). Thus `force_shared_ab=True` is strictly WLOG
    for 5x8, and compatible with full G_sym lex-leader symmetry breaking!
  - For 6x7: a no-shared-ray Bob basis can exclude up to 5^3 = 125 words and 7*125 = 875 >= 729,
    so `force_shared_ab` MUST default to False for 6x7.

Exact distinct-basis assumption (`no_dup_bases=True`):
  Strictly WLOG because if two Alice bases (resp. Bob bases) coincide as ray sets, replacing
  one copy by any new distinct orthonormal basis in C^3 (of which infinitely many exist)
  only adds rays to Alice words (resp. keeps the Bob cover intact), preserving zero
  surviving classical words. Note: a Bob basis IS allowed to coincide with an Alice basis.
"""
import itertools
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool


def slot_pair_order(m, n):
    """Canonical ordering of unordered cross-basis slot pairs, returning list of (kind, p, q)
    with p < q and kind in ('E', 'O'). Literal in `xs` is `-var(kind, p, q)` so False means True."""
    a_slots = list(range(3 * m))
    b_slots = list(range(3 * m, 3 * (m + n)))
    ab = [(p, q) for p in a_slots for q in b_slots]
    aa = [(p, q) for p in a_slots for q in a_slots if p // 3 < q // 3]
    bb = [(p, q) for p in b_slots for q in b_slots if p // 3 < q // 3]
    pairs = ab + aa + bb
    return [('E', p, q) for p, q in pairs] + [('O', p, q) for p, q in pairs]


def symmetry_generators(m, n, include_star=True):
    """Return a list of slot-permutation lists `perm` (length 3(m+n)) inside G_sym.
    Always contains all adjacent outcome transpositions and adjacent basis transpositions
    (which generate G_sym). If `include_star=True`, also adds transpositions swapping basis 0
    with every Alice basis x>=2, basis m with every Bob basis y>=2, and outcome 0 with outcome 2
    inside basis 0 and basis m (still involutions in G_sym, strictly stronger propagation for
    the E(0, 3m) head literal)."""
    S = 3 * (m + n)
    nb = m + n
    gens = []

    def add_swap_slots(swaps):
        perm = list(range(S))
        for u, v in swaps:
            perm[u], perm[v] = v, u
        gens.append(perm)

    # Outcome adjacent transpositions within each basis
    for b in range(nb):
        add_swap_slots([(3 * b, 3 * b + 1)])
        add_swap_slots([(3 * b + 1, 3 * b + 2)])
        if include_star and b in (0, m):
            add_swap_slots([(3 * b, 3 * b + 2)])

    # Alice basis adjacent transpositions
    for x in range(m - 1):
        add_swap_slots([(3 * x + i, 3 * (x + 1) + i) for i in range(3)])
    if include_star:
        for x in range(2, m):
            add_swap_slots([(i, 3 * x + i) for i in range(3)])

    # Bob basis adjacent transpositions
    for y in range(n - 1):
        b1, b2 = m + y, m + y + 1
        add_swap_slots([(3 * b1 + i, 3 * b2 + i) for i in range(3)])
    if include_star:
        for y in range(2, n):
            b1, b2 = m, m + y
            add_swap_slots([(3 * b1 + i, 3 * b2 + i) for i in range(3)])

    return gens


def lex_leq_reduced(xs, ys, pool, tag):
    """Exact CNF for `xs <=_lex ys` (False < True), dropping:
      1. indices where xs[k] == ys[k] (always equal),
      2. indices where the unordered pair {xs[k], ys[k]} already appeared at an earlier
         index (since reaching index k implies equality at all earlier indices, hence
         xs[k] == ys[k] already holds).
    Both reductions are 100% logically equivalent to full `xs <=_lex ys`."""
    filt = []
    seen_eq = set()
    for x, y in zip(xs, ys):
        if x == y:
            continue
        key = (x, y) if x < y else (y, x)
        if key in seen_eq:
            continue
        seen_eq.add(key)
        filt.append((x, y))
    if not filt:
        return []
    cls = []
    L = len(filt)
    # a[k] = "prefix 0..k-1 is equal"; a[0] is unconditionally True (no variable needed!)
    if L == 1:
        x, y = filt[0]
        return [[-x, y]]
    a = [None] + [pool.id((tag, k)) for k in range(1, L)]
    # k = 0: must have x <= y; and if x == y then a[1]
    x0, y0 = filt[0]
    cls.append([-x0, y0])
    cls.append([x0, y0, a[1]])
    cls.append([-x0, -y0, a[1]])
    for k in range(1, L - 1):
        xk, yk = filt[k]
        ak, ak1 = a[k], a[k + 1]
        cls.append([-ak, -xk, yk])
        cls.append([-ak, xk, yk, ak1])
        cls.append([-ak, -xk, -yk, ak1])
    # Last position k = L - 1: only need a[L-1] -> (x <= y)
    xl, yl = filt[L - 1]
    cls.append([-a[L - 1], -xl, yl])
    return cls


def apply_perm_to_matrices(Om, Em, perm):
    """Given slot matrices (Om, Em) and permutation `perm` where new slot `p` reads old slot `perm[p]`."""
    S = len(perm)
    Om2 = [[Om[perm[p]][perm[q]] for q in range(S)] for p in range(S)]
    Em2 = [[Em[perm[p]][perm[q]] for q in range(S)] for p in range(S)]
    return Om2, Em2


def key_vector(Om, Em, order):
    """Boolean tuple matching `xs` (where entry is `not E[p][q]` or `not O[p][q]`)."""
    out = []
    for kind, p, q in order:
        v = Em[p][q] if kind == 'E' else Om[p][q]
        out.append(not v)
    return tuple(out)


def canonicalize_to_symbreak(m, n, Om, Em, include_star=True, prefer_shared_ab=True):
    """Find an explicit permutation `g in G_sym` such that `(Om', Em')` satisfies every
    lex-leader generator constraint `xs <=_lex sigma(xs)` (and `E'[0][3m] = True` whenever
    `prefer_shared_ab=True` and any Alice-Bob shared ray exists).

    Returns (perm, Om', Em', steps) where `Om'[p][q] = Om[perm[p]][perm[q]]`.
    """
    S = 3 * (m + n)
    order = slot_pair_order(m, n)
    gens = symmetry_generators(m, n, include_star=include_star)
    perm = list(range(S))

    if prefer_shared_ab:
        # Place an Alice-Bob shared ray at (0, 3m) if any exists.
        found = None
        for x in range(m):
            for i in range(3):
                for y in range(n):
                    for j in range(3):
                        if Em[3 * x + i][3 * (m + y) + j]:
                            found = (x, i, y, j)
                            break
                    if found:
                        break
                if found:
                    break
            if found:
                break
        if found is not None:
            x, i, y, j = found
            # Swap Alice basis 0 <-> x, outcome 0 <-> i; Bob basis 0 <-> y, outcome 0 <-> j
            if x != 0:
                for k in range(3):
                    perm[k], perm[3 * x + k] = perm[3 * x + k], perm[k]
            if i != 0:
                perm[0], perm[i] = perm[i], perm[0]
            if y != 0:
                b0, by = 3 * m, 3 * (m + y)
                for k in range(3):
                    perm[b0 + k], perm[by + k] = perm[by + k], perm[b0 + k]
            if j != 0:
                b0 = 3 * m
                perm[b0], perm[b0 + j] = perm[b0 + j], perm[b0]

    Om_c, Em_c = apply_perm_to_matrices(Om, Em, perm)
    cur_key = key_vector(Om_c, Em_c, order)
    steps = 0
    while True:
        improved = False
        for g in gens:
            Om_t, Em_t = apply_perm_to_matrices(Om_c, Em_c, g)
            kt = key_vector(Om_t, Em_t, order)
            if kt < cur_key:
                # Compose: new[p] = cur[g[p]] = orig[perm[g[p]]]
                perm = [perm[g[p]] for p in range(S)]
                Om_c, Em_c = Om_t, Em_t
                cur_key = kt
                steps += 1
                improved = True
                break
        if not improved:
            break
    return perm, Om_c, Em_c, steps


def verify_shared_ray_necessity_5x8():
    """Exact proof (README sec. 2.3 + strengthened shared-ray count) that in any 5x8
    projective game at |Phi_3>:
      1. A Bob basis sharing 0 rays with all 5 Alice bases excludes at most 25 words
         (8 * 25 = 200 < 243), so >= 1 Alice-Bob basis pair must share a ray.
      2. A Bob basis sharing 1 ray with 1 Alice basis and 0 with the other 4 excludes
         at most 65 words (attained at n=(4,0,0): 3^4 - 2^4 = 65; 65 + 7 * 25 = 240 < 243),
         so the total number of Alice-Bob slot equalities E(a, b) is AT LEAST 2!
    (Checked by enumerating every possible 3x3 zero-pattern counts n0+n1+n2 <= k.)"""
    # 0 shared Alice bases: n0+n1+n2 <= 5, each Alice basis has <=1 zero with B
    max_0 = 0
    for n0 in range(6):
        for n1 in range(6 - n0):
            for n2 in range(6 - n0 - n1):
                cnt = (3 ** (5 - n0 - n1 - n2)) * (3**n0 - 2**n0) * (3**n1 - 2**n1) * (3**n2 - 2**n2)
                if cnt > max_0:
                    max_0 = cnt
    assert max_0 == 25 and 8 * max_0 == 200 < 243

    # Exactly 1 Alice basis shares exactly 1 ray (say b0 = a_{0,0}), remaining 4 have <=1 zero each
    max_1 = 0
    for n0 in range(5):
        for n1 in range(5 - n0):
            for n2 in range(5 - n0 - n1):
                # w0 = 0: b1, b2 already perp a_{0,0}; need b0 perp some ray in n0 bases
                c_eq = (3 ** (4 - n0)) * (3**n0 - 2**n0)
                # w0 in {1,2}: b0 already perp a_{0,w0}; need b1 and b2 each hit
                c_neq = 2 * (3 ** (4 - n1 - n2)) * (3**n1 - 2**n1) * (3**n2 - 2**n2)
                if c_eq + c_neq > max_1:
                    max_1 = c_eq + c_neq
    assert max_1 == 65 and max_1 + 7 * max_0 == 240 < 243
    return {'max_0_shared': max_0, '8x_max_0': 8 * max_0,
            'max_1_shared': max_1, 'max_1_plus_7x_max_0': max_1 + 7 * max_0,
            'total_words': 243}


def build_sat_sym(m, n,
                  no_dup_bases=True,
                  force_shared_ab=None,
                  min_shared_ab_eq=None,
                  use_symbreak=True,
                  include_star=True,
                  max_rays=None,
                  exact_rays=None,
                  exact_ab_shared_eq=None,
                  max_ab_shared_eq=None,
                  min_ab_shared_pairs=None,
                  add_bob_pt=False):
    """Build enhanced SAT formula for m x n projective PT at |Phi_3>.

    Parameters:
      force_shared_ab: if None, True iff (m, n) == (5, 8) (exact WLOG), else False.
      min_shared_ab_eq: optional lower bound on sum_{a in A, b in B} E(a, b).
        For (5, 8), >= 2 is strictly WLOG (see `verify_shared_ray_necessity_5x8()`).
      use_symbreak: add full G_sym lex-leader generator clauses (sound with force_shared_ab).
      max_rays / exact_rays: optional bound on total number of distinct rays R across all
        3(m+n) slots (R = sum_p is_rep[p], where is_rep[p] <-> AND_{q < p} not E(q, p)).
      exact_ab_shared_eq / max_ab_shared_eq: optional exact/upper bound on sum E(a, b).
      min_ab_shared_pairs: optional lower bound on number of (Alice basis, Bob basis) pairs
        sharing >= 1 ray.
      add_bob_pt: also add symmetric Bob-word exclusion clauses (redundant, optional).
    """
    if force_shared_ab is None:
        force_shared_ab = (m == 5 and n == 8)

    S = 3 * (m + n)
    nb = m + n
    basis = [p // 3 for p in range(S)]
    pool = IDPool()
    cnf = CNF()

    TRUE = pool.id('TRUE')
    cnf.append([TRUE])

    def same_basis(p, q):
        return basis[p] == basis[q]

    def O(p, q):
        if p == q:
            return -TRUE
        if same_basis(p, q):
            return TRUE
        if p > q:
            p, q = q, p
        return pool.id(('O', p, q))

    def E(p, q):
        if p == q:
            return TRUE
        if same_basis(p, q):
            return -TRUE
        if p > q:
            p, q = q, p
        return pool.id(('E', p, q))

    pairs = [(p, q) for p in range(S) for q in range(p + 1, S) if not same_basis(p, q)]
    # 1. Disjointness of E and O
    for p, q in pairs:
        cnf.append([-E(p, q), -O(p, q)])

    # 2. Equivalence relation + congruence with O
    for p, q in pairs:
        epq = E(p, q)
        for r in range(S):
            if r == p or r == q:
                continue
            cnf.append([-epq, -E(q, r), E(p, r)])
            cnf.append([-epq, -E(p, r), E(q, r)])
            cnf.append([-epq, -O(p, r), O(q, r)])
            cnf.append([-epq, O(p, r), -O(q, r)])

    # 3. C4-freeness (in C^3, two distinct rays have at most 1 common perpendicular)
    allpairs = [(p, q) for p in range(S) for q in range(p + 1, S)]
    for i, (p, q) in enumerate(allpairs):
        epq = E(p, q)
        for r, s in allpairs[i + 1:]:
            if r == p or r == q or s == p or s == q:
                continue
            lits = [-O(p, r), -O(q, r), -O(p, s), -O(q, s), epq, E(r, s)]
            if TRUE in lits:
                continue
            cnf.append([l for l in lits if l != -TRUE])

    # 4. Exact 3x3 unitary 2-zero rule (forces 0, 1, 4, or 6 zeros between every pair of bases)
    for b1, b2 in itertools.combinations(range(nb), 2):
        X = [3 * b1 + i for i in range(3)]
        Y = [3 * b2 + j for j in range(3)]
        for i, ip in itertools.combinations(range(3), 2):
            for j, jp in itertools.permutations(range(3), 2):
                cnf.append([-O(X[i], Y[j]), -O(X[ip], Y[jp]), E(X[ip], Y[j]), E(X[i], Y[jp])])

    # 5. Distinct bases within Alice and within Bob (strictly WLOG)
    if no_dup_bases:
        for grp in (range(m), range(m, m + n)):
            for b1, b2 in itertools.combinations(grp, 2):
                X = [3 * b1 + i for i in range(3)]
                Y = [3 * b2 + j for j in range(3)]
                for i, ip in itertools.combinations(range(3), 2):
                    for j, jp in itertools.permutations(range(3), 2):
                        cnf.append([-E(X[i], Y[j]), -E(X[ip], Y[jp])])

    # 6. Shared-ray constraints
    if force_shared_ab:
        cnf.append([E(0, 3 * m)])

    ab_e_lits = [E(p, q) for p in range(3 * m) for q in range(3 * m, S)]
    if min_shared_ab_eq is not None and min_shared_ab_eq > 0:
        if min_shared_ab_eq == 1:
            cnf.append(ab_e_lits)
        elif min_shared_ab_eq == 2 and force_shared_ab:
            # E(0, 3m) is already True, so just need one more!
            cnf.append([l for l in ab_e_lits if l != E(0, 3 * m)])
        else:
            cnf.extend(CardEnc.atleast(lits=ab_e_lits, bound=min_shared_ab_eq,
                                       vpool=pool, encoding=EncType.seqcounter).clauses)
    if exact_ab_shared_eq is not None:
        cnf.extend(CardEnc.equals(lits=ab_e_lits, bound=exact_ab_shared_eq,
                                  vpool=pool, encoding=EncType.seqcounter).clauses)
    elif max_ab_shared_eq is not None:
        if max_ab_shared_eq == 0:
            for l in ab_e_lits:
                cnf.append([-l])
        else:
            cnf.extend(CardEnc.atmost(lits=ab_e_lits, bound=max_ab_shared_eq,
                                      vpool=pool, encoding=EncType.seqcounter).clauses)

    if min_ab_shared_pairs is not None and min_ab_shared_pairs > 0:
        sh_vars = []
        for x in range(m):
            for y in range(n):
                sv = pool.id(('SH_AB', x, y))
                el = [E(3 * x + i, 3 * (m + y) + j) for i in range(3) for j in range(3)]
                cnf.append([-sv] + el)
                for l in el:
                    cnf.append([-l, sv])
                sh_vars.append(sv)
        cnf.extend(CardEnc.atleast(lits=sh_vars, bound=min_ab_shared_pairs,
                                   vpool=pool, encoding=EncType.seqcounter).clauses)

    # 7. Optional distinct ray count R = sum_p is_rep[p]
    rep_vars = None
    if max_rays is not None or exact_rays is not None:
        rep_vars = []
        for p in range(S):
            prev = [E(q, p) for q in range(p) if not same_basis(q, p)]
            if not prev:
                rep_vars.append(TRUE)
            else:
                rv = pool.id(('REP', p))
                # rv <-> AND_{q < p} not E(q, p)
                for l in prev:
                    cnf.append([-rv, -l])
                cnf.append([rv] + prev)
                rep_vars.append(rv)
        if exact_rays is not None:
            cnf.extend(CardEnc.equals(lits=rep_vars, bound=exact_rays,
                                      vpool=pool, encoding=EncType.seqcounter).clauses)
        elif max_rays is not None:
            cnf.extend(CardEnc.atmost(lits=rep_vars, bound=max_rays,
                                      vpool=pool, encoding=EncType.seqcounter).clauses)

    # 8. Pseudo-telepathy (Alice side)
    alice_slots = [[3 * x + o for o in range(3)] for x in range(m)]
    bob_slots = [[3 * m + 3 * y + b for b in range(3)] for y in range(n)]
    for w in itertools.product(range(3), repeat=m):
        ws = [alice_slots[x][w[x]] for x in range(m)]
        Xs = []
        for y in range(n):
            X = pool.id(('X', w, y))
            Xs.append(X)
            for b in bob_slots[y]:
                cnf.append([-X] + [O(a, b) for a in ws])
        cnf.append(Xs)

    if add_bob_pt:
        for v in itertools.product(range(3), repeat=n):
            vs = [bob_slots[y][v[y]] for y in range(n)]
            Ys = []
            for x in range(m):
                Y = pool.id(('Y', v, x))
                Ys.append(Y)
                for a in alice_slots[x]:
                    cnf.append([-Y] + [O(a, b) for b in vs])
            cnf.append(Ys)

    # 9. Full G_sym lex-leader symmetry breaking (sound!)
    n_sym_clauses = 0
    if use_symbreak:
        order = slot_pair_order(m, n)
        xs = [-(E(p, q) if kind == 'E' else O(p, q)) for kind, p, q in order]
        gens = symmetry_generators(m, n, include_star=include_star)
        for gi, g in enumerate(gens):
            ys = [-(E(g[p], g[q]) if kind == 'E' else O(g[p], g[q])) for kind, p, q in order]
            scls = lex_leq_reduced(xs, ys, pool, ('lex', gi))
            cnf.extend(scls)
            n_sym_clauses += len(scls)

    meta = {
        'm': m, 'n': n, 'S': S,
        'vars': pool.top, 'clauses': len(cnf.clauses),
        'sym_clauses': n_sym_clauses,
        'force_shared_ab': force_shared_ab,
        'min_shared_ab_eq': min_shared_ab_eq,
        'use_symbreak': use_symbreak,
    }
    return cnf, pool, O, E, meta


def decode_model(model, m, n, O, E):
    ms = {l for l in model if l > 0}
    S = 3 * (m + n)
    def val(lit):
        return (lit in ms) if lit > 0 else (-lit not in ms)
    Om = [[val(O(p, q)) if p != q else False for q in range(S)] for p in range(S)]
    Em = [[val(E(p, q)) for q in range(S)] for p in range(S)]
    return Om, Em
