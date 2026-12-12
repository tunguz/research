#!/usr/bin/env python3
"""Independent EXACT re-check of condition (i) of followup/README.md (PC-1816):

    a pure state sum_i s_i|ii> (amplitudes s1>=s2>=s3) admits no pseudo-telepathy
    game unless s1 < s2 + s3.

Written from scratch (no code shared with attack/state/inequalities/).  All arithmetic
is exact over Q(i) (fractions.Fraction).  Representation used here:

  * a local measurement (after rank-one refinement) is a list of (mu, y) with mu > 0
    rational and y in Q(i)^3, sum mu y y^dag = I  (for Alice y = conj(alpha), Bob y = beta);
  * the filtered vector is D^{1/2} y with D = diag(s1,s2,s3); hence the outcome pair
    has positive probability iff  y^dag D z != 0,  and the normalized squared overlap of
    the filtered vector with axis e1 is  c(y) = s1|y1|^2 / (y^dag D y).
    (Overall scale of D is irrelevant, so s may be any nonnegative rationals.)

Checks performed for every random/adversarial instance with s1 >= s2 + s3:
  A. README construction: strict-majority vector (c > 1/2) where available, else (tied
     frame, all c == 1/2 exactly, asserted) a vector with f(u) > 0 for one common real
     functional f nonzero on all tied transverse vectors (f chosen on the FILTERED
     transverse coordinates; when s3 = 0 it must ignore coordinate 3).
  B. Alternative proof (perturbed axis): axis m = e1 + eps*w (unfiltered parametrisation
     of the filtered axis D^{1/2} m); select vectors with overlap > 1/2 with that axis.
  C. SAT (cadical195) on the exact orthogonality graph: does ANY selection exist that is
     pairwise non-orthogonal across frames (all pairs) / across parties?
  D. Brute force count of good selections when the selection space is small, plus the
     count of BAD selections among "c >= 1/2" choices (shows the tie-break matters).
Every selection produced by A and B is re-verified exactly (all cross-frame pairs).

Negative control: the real analogue of Cabello's configuration (followup README) at
D = I must be UNSAT across parties with 11 Bob settings and SAT with 10; the same
measurements at tie spectra must be classical (A, B, C succeed).
"""
import sys, json, time, random, itertools
from fractions import Fraction as F

# ----------------------------------------------------------------------------- Q(i)
class G:
    __slots__ = ('r', 'i')
    def __init__(self, r=0, i=0):
        self.r = r if isinstance(r, F) else F(r)
        self.i = i if isinstance(i, F) else F(i)
    def __add__(a, b):
        b = b if isinstance(b, G) else G(b); return G(a.r + b.r, a.i + b.i)
    __radd__ = __add__
    def __sub__(a, b):
        b = b if isinstance(b, G) else G(b); return G(a.r - b.r, a.i - b.i)
    def __rsub__(a, b):
        b = b if isinstance(b, G) else G(b); return G(b.r - a.r, b.i - a.i)
    def __mul__(a, b):
        if not isinstance(b, G): b = G(b)
        return G(a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r)
    __rmul__ = __mul__
    def __neg__(a): return G(-a.r, -a.i)
    def conj(a): return G(a.r, -a.i)
    def abs2(a): return a.r * a.r + a.i * a.i
    def __truediv__(a, b):
        if not isinstance(b, G): b = G(b)
        d = b.abs2(); n = a * b.conj(); return G(n.r / d, n.i / d)
    def iszero(a): return a.r == 0 and a.i == 0
    def __eq__(a, b):
        b = b if isinstance(b, G) else G(b); return a.r == b.r and a.i == b.i
    def __hash__(self): return hash((self.r, self.i))
    def __repr__(self): return f"({self.r}{'+' if self.i >= 0 else '-'}{abs(self.i)}i)"

ZERO, ONE = G(0), G(1)

def ipD(y, z, s):            # y^dag D z
    t = G(0)
    for k in range(3):
        if s[k] != 0:
            t = t + y[k].conj() * z[k] * s[k]
    return t

def nD(y, s): return ipD(y, y, s).r

def c1(y, s):
    n = nD(y, s)
    return s[0] * y[0].abs2() / n

def frame_resolves_identity(frame):
    for a in range(3):
        for b in range(3):
            t = G(0)
            for mu, y in frame:
                t = t + y[a] * y[b].conj() * mu
            if not (t == (ONE if a == b else ZERO)):
                return False
    return True

# ----------------------------------------------------------------------------- generators
def rq(rng, k=3):
    return F(rng.randint(-k, k), rng.randint(1, k))

def rg(rng, k=3):
    return G(rq(rng, k), rq(rng, k))

def unit_complex(rng, k=6):
    m, n = rng.randint(-k, k), rng.randint(-k, k)
    if m == 0 and n == 0: m = 1
    d = m * m + n * n
    return G(F(m * m - n * n, d), F(2 * m * n, d))

def matinv(M):
    n = len(M)
    A = [list(row) + [ONE if i == j else ZERO for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = next(r for r in range(col, n) if not A[r][col].iszero())
        A[col], A[piv] = A[piv], A[col]
        p = A[col][col]
        A[col] = [x / p for x in A[col]]
        for r in range(n):
            if r != col and not A[r][col].iszero():
                f = A[r][col]
                A[r] = [x - f * y for x, y in zip(A[r], A[col])]
    return [row[n:] for row in A]

def matmul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), G(0)) for j in range(len(B[0]))]
            for i in range(len(A))]

def cayley_unitary(n, rng, k=2):
    A = [[ZERO] * n for _ in range(n)]
    for j in range(n):
        A[j][j] = G(0, rq(rng, k))
        for l in range(j + 1, n):
            z = rg(rng, k); A[j][l] = z; A[l][j] = -z.conj()
    IpA = [[(ONE if i == j else ZERO) + A[i][j] for j in range(n)] for i in range(n)]
    ImA = [[(ONE if i == j else ZERO) - A[i][j] for j in range(n)] for i in range(n)]
    U = matmul(ImA, matinv(IpA))
    # exact unitarity check
    for i in range(n):
        for j in range(n):
            t = sum((U[k][i].conj() * U[k][j] for k in range(n)), G(0))
            assert t == (ONE if i == j else ZERO)
    return U

def basis_frame(rng):
    U = cayley_unitary(3, rng)
    return [(F(1), tuple(U[r][c] for r in range(3))) for c in range(3)]

def povm_frame(rng, n=None):
    n = n or rng.choice([4, 5])
    W = cayley_unitary(n, rng)
    fr = []
    for c in range(n):
        y = tuple(W[r][c] for r in range(3))
        if any(not v.iszero() for v in y):
            fr.append((F(1), y))
    return fr

def quadric_point(s, rng, k=4):
    """Rational point (1,a,b) with s2|a|^2 + s3|b|^2 = s1 (requires s1 = s2 + s3)."""
    s1, s2, s3 = s
    while True:
        d = [F(rng.randint(-k, k), rng.randint(1, k)) for _ in range(4)]
        q = s2 * (d[0] ** 2 + d[1] ** 2) + s3 * (d[2] ** 2 + d[3] ** 2)
        if q == 0: continue
        t = -2 * (s2 * d[0] + s3 * d[2]) / q
        x = [F(1) + t * d[0], t * d[1], F(1) + t * d[2], t * d[3]]
        a, b = G(x[0], x[1]), G(x[2], x[3])
        if s2 * a.abs2() + s3 * b.abs2() == s1:
            return a, b

def tied_sign_frame(s, rng):
    """Frame whose filtered vectors ALL have c = 1/2 exactly (s1 = s2 + s3): coordinate-sign
    orbits {(1, +-a, +-b)} of one or two seeds, weighted to resolve I."""
    s1, s2, s3 = s
    assert s1 == s2 + s3
    if s3 == 0:                       # need s2|a|^2 = s1 -> |a| = 1 (s1 = s2); b free, use |b|=1
        a, b = unit_complex(rng), unit_complex(rng)
        return [(F(1, 4), (ONE, sa * a, sb * b)) for sa in (1, -1) for sb in (1, -1)]
    if rng.random() < 0.3:            # single seed with |a| = |b| = 1
        a, b = unit_complex(rng), unit_complex(rng)
        return [(F(1, 4), (ONE, sa * a, sb * b)) for sa in (1, -1) for sb in (1, -1)]
    while True:
        a1, b1 = quadric_point(s, rng); a2, b2 = quadric_point(s, rng)
        x1, x2 = a1.abs2(), a2.abs2()
        if (x1 - 1) * (x2 - 1) < 0: break
    m1 = (1 - x2) / (x1 - x2); m2 = 1 - m1
    fr = []
    for (m, a, b) in ((m1, a1, b1), (m2, a2, b2)):
        for sa in (1, -1):
            for sb in (1, -1):
                fr.append((m / 4, (ONE, sa * a, sb * b)))
    return fr

def solve_exact(cols, rhs):
    """Solve sum_k x_k cols[k] = rhs exactly (cols linearly independent); None if inconsistent."""
    n, m = len(rhs), len(cols)
    A = [[cols[k][i] for k in range(m)] + [rhs[i]] for i in range(n)]
    r = 0; pivcols = []
    for c in range(m):
        piv = next((i for i in range(r, n) if A[i][c] != 0), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        p = A[r][c]; A[r] = [v / p for v in A[r]]
        for i in range(n):
            if i != r and A[i][c] != 0:
                f = A[i][c]; A[i] = [u - f * v for u, v in zip(A[i], A[r])]
        pivcols.append(c); r += 1
        if r == n: break
    for i in range(r, n):
        if A[i][m] != 0: return None
    if len(pivcols) < m: return None
    x = [F(0)] * m
    for i, c in enumerate(pivcols): x[c] = A[i][m]
    return x

def vecH(y):   # real 9-vector of y y^dag
    M = [[y[a] * y[b].conj() for b in range(3)] for a in range(3)]
    return [M[0][0].r, M[1][1].r, M[2][2].r, M[0][1].r, M[0][1].i, M[0][2].r, M[0][2].i,
            M[1][2].r, M[1][2].i]

def tied_lp_frame(s, rng, N=26, tries=20):
    """Generic (non sign-symmetric) tied frame: random tied rational vectors, vertex of the
    LP {mu >= 0 : sum mu y y^dag = I} found by HiGHS, then re-solved and checked EXACTLY."""
    import numpy as np
    from scipy.optimize import linprog
    s1, s2, s3 = s
    for _ in range(tries):
        Y = []
        for _ in range(N):
            if s3 == 0:
                a, b = unit_complex(rng), rg(rng)
            else:
                a, b = quadric_point(s, rng)
            ph = unit_complex(rng)              # overall phase (irrelevant, but exercises code)
            Y.append((ph, ph * a, ph * b))
        if s3 == 0:
            Y.append((ZERO, ZERO, ONE))         # e3 has zero filtered vector
        cols = [vecH(y) for y in Y]
        rhs = [F(1), F(1), F(1)] + [F(0)] * 6
        A = np.array([[float(c[i]) for c in cols] for i in range(9)])
        res = linprog(c=[rng.random() + 0.1 for _ in Y], A_eq=A, b_eq=[float(v) for v in rhs],
                      bounds=[(0, None)] * len(Y), method='highs')
        if res.status != 0: continue
        S = [k for k, v in enumerate(res.x) if v > 1e-9]
        x = solve_exact([cols[k] for k in S], rhs)
        if x is None or any(v <= 0 for v in x): continue
        fr = [(x[j], Y[k]) for j, k in enumerate(S)]
        if frame_resolves_identity(fr):
            return fr
    return None

def rot_D_preserving(frame, s, rng):
    """Apply a unitary commuting with D (diag phases; full U(2) on coords 2,3 if s2 = s3)."""
    if s[1] == s[2]:
        V = cayley_unitary(2, rng)
        U = [[ONE, ZERO, ZERO], [ZERO, V[0][0], V[0][1]], [ZERO, V[1][0], V[1][1]]]
    else:
        U = [[ONE, ZERO, ZERO], [ZERO, unit_complex(rng), ZERO], [ZERO, ZERO, unit_complex(rng)]]
    return [(mu, tuple(sum((U[i][j] * y[j] for j in range(3)), G(0)) for i in range(3)))
            for mu, y in frame]

def negate_transverse(frame):
    return [(mu, (y[0], -y[1], -y[2])) for mu, y in frame]

def mixture(fr1, fr2):
    return [(mu / 2, y) for mu, y in fr1] + [(mu / 2, y) for mu, y in fr2]

# ----------------------------------------------------------------------------- selections
def live(frame, s):
    return [y for mu, y in frame if nD(y, s) != 0]

def method_A(frames, s, rng):
    s1, s2, s3 = s
    L = [live(fr, s) for fr in frames]
    tied_z = []
    kinds = []
    for vs in L:
        cs = [c1(y, s) for y in vs]
        if max(cs) > F(1, 2):
            kinds.append('strict')
        else:
            assert all(c == F(1, 2) for c in cs), "frame with max c < 1/2: averaging violated"
            kinds.append('tied')
            for y in vs:
                tied_z.append((y[1] / y[0], y[2] / y[0]))
    # functional on FILTERED transverse u = (sqrt(s2/s1) z1, sqrt(s3/s1) z2); in z-coordinates
    # f(z) = Re(conj(w1) z1 + conj(w2) z2) with w2 := 0 when s3 = 0.
    for attempt in range(200):
        w1, w2 = rg(rng, 5), rg(rng, 5)
        if s3 == 0: w2 = ZERO
        f = lambda z: (w1.conj() * z[0] + w2.conj() * z[1]).r
        if all(f(z) != 0 for z in tied_z): break
    else:
        raise RuntimeError('no functional found')
    sel = []
    for vs, kd in zip(L, kinds):
        if kd == 'strict':
            cand = [y for y in vs if c1(y, s) > F(1, 2)]
        else:
            cand = [y for y in vs if f((y[1] / y[0], y[2] / y[0])) > 0]
            assert cand, "tied frame without f>0 vector: mean-zero violated"
        sel.append(rng.choice(cand))
    return sel, kinds

def method_B(frames, s, rng):
    L = [live(fr, s) for fr in frames]
    for attempt in range(50):
        w = (rg(rng, 5), rg(rng, 5))
        for e in range(1, 60):
            eps = F(1, 2 ** e)
            m = (ONE, w[0] * eps, w[1] * eps)
            mm = nD(m, s)
            sel = []
            ok = True
            for vs in L:
                cand = []
                for y in vs:
                    ov = ipD(m, y, s).abs2() / (mm * nD(y, s))
                    if ov > F(1, 2): cand.append(y)
                if not cand: ok = False; break
                sel.append(rng.choice(cand))
            if ok:
                return sel, e, attempt
    return None, None, None

def verify_selection(sel, s, parties=None):
    for i in range(len(sel)):
        for j in range(i + 1, len(sel)):
            if parties is not None and parties[i] == parties[j]:
                continue
            if ipD(sel[i], sel[j], s).iszero():
                return False
    return True

def sat_exists(frames, s, parties=None):
    from pysat.solvers import Solver
    L = [live(fr, s) for fr in frames]
    var = {}; nxt = 1
    for fi, vs in enumerate(L):
        for k in range(len(vs)):
            var[(fi, k)] = nxt; nxt += 1
    sol = Solver(name='cadical195')
    for fi, vs in enumerate(L):
        sol.add_clause([var[(fi, k)] for k in range(len(vs))])
    nedges = 0
    for fi in range(len(L)):
        for fj in range(fi + 1, len(L)):
            if parties is not None and parties[fi] == parties[fj]:
                continue
            for a, ya in enumerate(L[fi]):
                for b, yb in enumerate(L[fj]):
                    if ipD(ya, yb, s).iszero():
                        sol.add_clause([-var[(fi, a)], -var[(fj, b)]]); nedges += 1
    r = sol.solve(); sol.delete()
    return r, nedges

def brute(frames, s, limit=200000):
    L = [live(fr, s) for fr in frames]
    tot = 1
    for vs in L: tot *= len(vs)
    if tot > limit: return None
    n = len(L)
    orth = {}
    for fi in range(n):
        for fj in range(fi + 1, n):
            orth[(fi, fj)] = [[ipD(a, b, s).iszero() for b in L[fj]] for a in L[fi]]
    good = 0
    for choice in itertools.product(*[range(len(vs)) for vs in L]):
        if all(not orth[(i, j)][choice[i]][choice[j]] for i in range(n) for j in range(i + 1, n)):
            good += 1
    # bad selections among c >= 1/2 candidates (would a naive majority rule fail?)
    half = [[k for k, y in enumerate(vs) if c1(y, s) >= F(1, 2)] for vs in L]
    bad_half = 0; tot_half = 1
    for h in half: tot_half *= len(h)
    if tot_half <= limit:
        for choice in itertools.product(*half):
            if any(orth[(i, j)][choice[i]][choice[j]] for i in range(n) for j in range(i + 1, n)):
                bad_half += 1
    else:
        bad_half = None
    return dict(total=tot, good=good, half_total=tot_half, half_bad=bad_half)

# ----------------------------------------------------------------------------- real analogue
def real_analogue():
    M = [[1, 2, 2], [2, 1, -2], [2, -2, 1]]
    alice = [[(F(1), tuple(G(1 if r == c else 0) for r in range(3))) for c in range(3)]]
    for s2 in (1, -1):
        for s3 in (1, -1):
            sg = (1, s2, s3)
            alice.append([(F(1), tuple(G(F(sg[r] * M[r][c], 3)) for r in range(3)))
                          for c in range(3)])
    bob = []
    for (i, j) in ((0, 1), (0, 2), (1, 2)):
        k = 3 - i - j
        for (a, b) in ((1, 1), (1, 2), (2, 1)):
            e = [0, 0, 0]; e[k] = 1
            v1 = [0, 0, 0]; v1[i] = a; v1[j] = b
            v2 = [0, 0, 0]; v2[i] = b; v2[j] = -a
            fr = []
            for v in (e, v1, v2):
                n2 = sum(x * x for x in v)
                fr.append((F(1, n2), tuple(G(x) for x in v)))
            bob.append(fr)
    tenth = []
    for r, w in ((1, F(5, 128)), (3, F(3, 128))):
        for s2 in (1, -1):
            for s3 in (1, -1):
                tenth.append((w, (G(r), G(2 * s2), G(2 * s3))))
    bob.append(tenth)
    bob.append([(w, (y[1], y[0], y[2])) for w, y in tenth])
    for fr in alice + bob:
        assert frame_resolves_identity(fr)
    return alice, bob

def surviving_alice_words(alice, bob, s):
    LA = [live(fr, s) for fr in alice]
    LB = [live(fr, s) for fr in bob]
    surv = 0
    for word in itertools.product(*LA):
        if all(any(all(not ipD(a, b, s).iszero() for a in word) for b in vs) for vs in LB):
            surv += 1
    return surv

# ----------------------------------------------------------------------------- driver
TIE_SPECTRA = [(2, 1, 1), (3, 2, 1), (5, 3, 2), (25, 16, 9), (7, 4, 3), (13, 12, 1), (1, 1, 0)]
STRICT_SPECTRA = [(3, 1, 1), (5, 2, 1), (4, 2, 1), (2, 1, 0), (1, 0, 0), (21, 10, 10)]

def make_instance(s, rng, tie, mode='mixed'):
    m = rng.randint(2, 7) if mode == 'mixed' else rng.randint(2, 10)
    frames = []
    base_tied = None
    for _ in range(m):
        r = rng.random() if mode == 'mixed' else 0.0
        if tie and r < 0.55:
            if base_tied is None or rng.random() < 0.4:
                fr = tied_sign_frame(s, rng) if rng.random() < 0.5 else tied_lp_frame(s, rng)
                if fr is None:
                    fr = tied_sign_frame(s, rng)
                base_tied = fr
            else:                         # adversarial: negated / rotated copies of a tied frame
                op = rng.choice(['neg', 'rot', 'negrot', 'same'])
                fr = base_tied
                if op in ('neg', 'negrot'): fr = negate_transverse(fr)
                if op in ('rot', 'negrot'): fr = rot_D_preserving(fr, s, rng)
        elif tie and r < 0.7:
            fr = mixture(tied_sign_frame(s, rng), basis_frame(rng))
        elif r < 0.85:
            fr = basis_frame(rng)
        else:
            fr = povm_frame(rng)
        assert frame_resolves_identity(fr)
        frames.append(fr)
    return frames

def run(seed, n_per_spectrum, out):
    rng = random.Random(seed)
    t0 = time.time()
    rec = dict(seed=seed, instances=[], summary={})
    fails = []
    stats = dict(n=0, tied_frames=0, inst_with_tied=0, sat_all=0, sat_cross=0, A_ok=0, B_ok=0,
                 brute_done=0, brute_min_good=None, inst_half_bad=0, max_eps_exp=0)
    for tie, spectra, mode in ((True, TIE_SPECTRA, 'mixed'), (True, TIE_SPECTRA, 'alltied'),
                               (False, STRICT_SPECTRA, 'mixed')):
        for s in spectra:
            s = tuple(F(x) for x in s)
            assert s[0] >= s[1] + s[2] and s[0] >= s[1] >= s[2] >= 0
            for it in range(n_per_spectrum):
                frames = make_instance(s, rng, tie, mode)
                parties = [k % 2 for k in range(len(frames))]
                selA, kinds = method_A(frames, s, rng)
                okA = verify_selection(selA, s)
                selB, eexp, att = method_B(frames, s, rng)
                okB = selB is not None and verify_selection(selB, s)
                sat_all, ne = sat_exists(frames, s)
                sat_x, _ = sat_exists(frames, s, parties)
                br = brute(frames, s)
                ntied = kinds.count('tied')
                stats['n'] += 1
                stats['tied_frames'] += ntied
                stats['inst_with_tied'] += ntied > 0
                stats['sat_all'] += bool(sat_all); stats['sat_cross'] += bool(sat_x)
                stats['A_ok'] += okA; stats['B_ok'] += okB
                if okB: stats['max_eps_exp'] = max(stats['max_eps_exp'], eexp)
                if br is not None:
                    stats['brute_done'] += 1
                    g = br['good']
                    stats['brute_min_good'] = g if stats['brute_min_good'] is None else min(stats['brute_min_good'], g)
                    if br['half_bad']: stats['inst_half_bad'] += 1
                item = dict(s=[str(x) for x in s], tie=tie, mode=mode, m=len(frames),
                            frame_sizes=[len(live(fr, s)) for fr in frames], kinds=kinds,
                            orth_edges=ne, A_ok=okA, B_ok=okB, B_eps_exp=eexp, B_retries=att,
                            sat_all=bool(sat_all), sat_cross=bool(sat_x), brute=br)
                rec['instances'].append(item)
                if not (okA and okB and sat_all and sat_x and (br is None or br['good'] > 0)):
                    fails.append(item)
            print(f"[{time.time()-t0:7.1f}s] mode={mode} s={tuple(str(x) for x in s)} done; stats={stats}", flush=True)
    rec['summary'] = stats
    rec['failures'] = fails
    # ---------------- negative / positive control: real analogue
    alice, bob = real_analogue()
    ctrl = {}
    for s in [(1, 1, 1), (2, 1, 1), (3, 2, 1), (5, 3, 2), (25, 16, 9), (1, 1, 0), (3, 1, 1)]:
        s = tuple(F(x) for x in s)
        frames = alice + bob
        parties = [0] * len(alice) + [1] * len(bob)
        sat11, ne11 = sat_exists(frames, s, parties)
        sat10, _ = sat_exists(alice + bob[:10], s, [0] * len(alice) + [1] * 10)
        surv = [surviving_alice_words(alice, bob[:k], s) for k in (9, 10, 11)]
        entry = dict(sat_cross_11=bool(sat11), cross_orth_edges_11=ne11, sat_cross_10=bool(sat10),
                     surviving_alice_words_after_9_10_11=surv)
        if s[0] >= s[1] + s[2]:
            selA, kinds = method_A(frames, s, rng)
            selB, eexp, att = method_B(frames, s, rng)
            entry.update(A_ok=verify_selection(selA, s), B_ok=selB is not None and verify_selection(selB, s),
                         kinds=kinds, B_eps_exp=eexp)
        ctrl[','.join(str(x) for x in s)] = entry
        print('control', s, entry, flush=True)
    rec['real_analogue_control'] = ctrl
    rec['elapsed_s'] = time.time() - t0
    with open(out, 'w') as fh:
        json.dump(rec, fh, indent=1, default=str)
    print('FAILURES:', len(fails))
    print('SUMMARY:', json.dumps(stats))
    return fails

if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 20261206
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    out = sys.argv[3] if len(sys.argv) > 3 else 'results/exact_triangle_verify.json'
    fails = run(seed, n, out)
    sys.exit(1 if fails else 0)
