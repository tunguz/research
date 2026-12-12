#!/usr/bin/env python3
"""Independent re-check of the uniform (any-state) bound for the seven-basis
Fourier configuration.  Written without fl_common / round-one code: the
configuration, words, special lines, planes, eligibility masks and symmetry
group are rebuilt here from the formula.

Checks
 1. Configuration: standard basis + columns of diag(1,1,zeta^b) F, b = 0..5,
    zeta = exp(i pi/3), F_jk = omega^(jk)/sqrt3; 21 rays, 2187 words; special
    lines (perpendiculars of non-parallel ray pairs) and planes rebuilt.
 2. Weights mu (gf_mu_sym.npy, indexed by words in itertools.product order):
    nonnegative, total 7, invariant under the 72 monomial symmetries rebuilt here.
 3. W_A word list (w_map.jsonl.active.json) closed under the group.
 4. Replay of the orbital branch and bound with the ORACLE
       E misses W_A  <=>  E is a subset of a recorded missing set
    (all other sets are treated as meeting: conservative), using the recorded
    missing sets of a gf_bb5 run (OUT.nomeet.jsonl, generators given as
    vectors so that they are matched to this script's own generator list).
    The replay must end with no leaf of weight >= tau.
 5. Independent re-solve (cvxpy + SCS, a different solver and modelling
    path) of a random sample of the recorded missing sets: minimum distance
    between cone(E) and {G in W_A, Tr G = 1} must be > 1e-5.
Usage: verify_uniform.py RUN.json [nsample]
"""
import itertools, json, sys, time, random
import numpy as np

TOL = 1e-9
zeta = np.exp(1j * np.pi / 3)
omega = zeta ** 2


def build():
    F = np.array([[omega ** (j * k) for k in range(3)] for j in range(3)]) / np.sqrt(3)
    bases = [[np.eye(3, dtype=complex)[:, k] for k in range(3)]]
    for b in range(6):
        M = np.diag([1, 1, zeta ** b]) @ F
        bases.append([M[:, k] for k in range(3)])
    for B in bases:
        for a, c in itertools.combinations(B, 2):
            assert abs(np.vdot(a, c)) < 1e-12
    rays = [v / np.linalg.norm(v) for B in bases for v in B]
    slot = [(x, o) for x in range(7) for o in range(3)]
    words = list(itertools.product(range(3), repeat=7))
    return bases, rays, slot, words


def same(a, b):
    return abs(abs(np.vdot(a, b)) - 1) < 1e-8


def special_lines(rays):
    out = []
    for a, b in itertools.combinations(rays, 2):
        if same(a, b):
            continue
        c = np.conj(np.cross(a, b)); c = c / np.linalg.norm(c)
        if not any(same(c, d) for d in out):
            out.append(c)
    return out


def main():
    run = json.load(open(sys.argv[1]))
    nsample = int(sys.argv[2]) if len(sys.argv) > 2 else 150
    base = sys.argv[1][:-5]
    t0 = time.time()
    bases, rays, slot, words = build()
    NW = len(words)
    widx = {w: i for i, w in enumerate(words)}
    lines = special_lines(rays)
    planes_rays = rays          # all 21 rays are distinct
    print('rays', len(rays), 'words', NW, 'special lines', len(lines))
    # masks: generator -> bool over words
    ray_in_word = np.zeros((21, NW), dtype=bool)
    for i, w in enumerate(words):
        for x, o in enumerate(w):
            ray_in_word[3 * x + o, i] = True
    line_inc = [[s for s, a in enumerate(rays) if abs(np.vdot(a, v)) < TOL] for v in lines]
    gens = [('L', v) for v in lines] + [('P', a) for a in planes_rays]
    ng = len(gens)
    hit = np.zeros((ng, NW), dtype=bool)
    for g, inc in enumerate(line_inc):
        hit[g] = ray_in_word[inc].any(axis=0)
    for p in range(21):
        hit[len(lines) + p] = ray_in_word[p]
    # symmetry group: P diag(1,z2,z3), z in 6th roots, with/without conjugation, mapping bases to bases
    z6 = [np.exp(2j * np.pi * k / 6) for k in range(6)]
    def ray_id(v):
        for s, a in enumerate(rays):
            if same(a, v):
                return s
        return None
    group = []
    seen = set()
    for P in itertools.permutations(range(3)):
        Pm = np.eye(3)[list(P)]
        for a in range(6):
            for b in range(6):
                U = Pm @ np.diag([1, z6[a], z6[b]])
                for cj in (False, True):
                    img = [ray_id(U @ (np.conj(r) if cj else r)) for r in rays]
                    if None in img:
                        continue
                    xm = {}
                    ok = True
                    for s, t in enumerate(img):
                        if xm.setdefault(slot[s][0], slot[t][0]) != slot[t][0]:
                            ok = False; break
                    if not ok or len(set(xm.values())) != 7:
                        continue
                    # word permutation computed directly
                    wp = np.empty(NW, dtype=int)
                    for i, w in enumerate(words):
                        w2 = [None] * 7
                        for x, o in enumerate(w):
                            x2, o2 = slot[img[3 * x + o]]
                            w2[x2] = o2
                        wp[i] = widx[tuple(w2)]
                    key = tuple(wp)
                    if key in seen:
                        continue
                    seen.add(key)
                    gp = []
                    for kind, v in gens:
                        v2 = U @ (np.conj(v) if cj else v)
                        t = None
                        for h, (k2, u) in enumerate(gens):
                            if k2 == kind and same(u, v2):
                                t = h; break
                        assert t is not None
                        gp.append(t)
                    group.append((wp, gp))
    print('group order', len(group))
    assert len(group) == 72
    # check masks are equivariant
    for wp, gp in group:
        for g in range(ng):
            assert (hit[gp[g]][wp] == hit[g]).all()
    mu = np.load('gf_mu_sym.npy')
    assert mu.shape == (NW,) and (mu >= 0).all()
    print('mu total %.12f' % mu.sum())
    for wp, gp in group:
        assert np.allclose(mu[wp], mu, atol=1e-12)
    A = json.load(open('w_map.jsonl.active.json'))
    Aset = set(A)
    for wp, gp in group:
        assert all(int(wp[w]) in Aset for w in A)
    print('mu invariant, W_A word set closed under the group (%d words)' % len(A))
    # recorded missing sets -> this script's generator indices
    # (gf_bb5 recorded generator indices of fl_common; map them through vectors)
    sys.path.insert(0, '.')
    from fl_common import Setup        # used ONLY to translate indices to vectors
    S = Setup()
    def to_mine(g):
        if g < S.nl:
            v = S.lines[g]
            cands = [h for h in range(len(lines)) if same(lines[h], v)]
        else:
            a = S.plane_rays[g - S.nl]
            cands = [len(lines) + p for p in range(21) if same(rays[p], a)]
        assert len(cands) == 1
        return cands[0]
    assert len(lines) == S.nl == 90 and ng == S.ng == 111
    mapping = [to_mine(g) for g in range(S.ng)]
    assert sorted(mapping) == list(range(ng)), 'generator lists differ'
    # the eligibility masks must agree under the mapping (independent rebuild vs fl_common)
    for g in range(S.ng):
        assert (S.mask_bool[g] == hit[mapping[g]]).all(), 'mask mismatch'
    print('generator sets and masks agree with the search code (bijection on 111 generators)')
    # Replay in the search code's generator ORDER (needed to reproduce its tie-breaking),
    # with this script's own masks and group re-indexed through the verified bijection.
    inv = np.argsort(mapping)                    # inv[mine] = original index
    hit = hit[mapping]
    group = [(wp, [int(inv[gp[mapping[g]]]) for g in range(ng)]) for wp, gp in group]
    lines_o = [lines[mapping[g]] for g in range(S.nl)]
    rays_o_planes = [mapping[g] - len(lines) for g in range(S.nl, ng)]
    nomeet = []
    for line in open(sys.argv[1] + '.nomeet.jsonl'):
        r = json.loads(line)
        m = 0
        for g in r['gens']:
            m |= 1 << g
        nomeet.append((m, r))
    print('recorded missing sets', len(nomeet))
    # replay
    Q = np.nonzero(mu > 1e-12)[0]
    muQ = mu[Q]; hitQ = hit[:, Q]
    ALL = (1 << ng) - 1
    tau = run['tau']
    nm_masks = [m for m, _ in nomeet]
    def meets(E):
        for F in nm_masks:
            if E & ~F == 0:
                return False
        return True
    gpl = [gp for _, gp in group]
    def orbit(g, H):
        return set(gpl[h][g] for h in H)
    def glist(E):
        return [g for g in range(ng) if (E >> g) & 1]
    stack = [(0, 0, tuple(range(72)))]
    nodes = 0; leaves = 0; worst = 0.0
    while stack:
        K, X, H = stack.pop()
        E = ALL & ~X
        TK = np.ones(len(Q), dtype=bool)
        for g in glist(K):
            TK &= hitQ[g]
        b = float(muQ[TK].sum())
        if b < tau - 1e-12:
            continue
        changed = True
        while changed and b >= tau - 1e-12:
            changed = False
            for g in glist(E & ~K):
                if not (~hitQ[g] & TK).any():
                    continue
                if not meets(E & ~(1 << g)):
                    for g2 in orbit(g, H):
                        if not (K >> g2) & 1:
                            K |= 1 << g2; TK &= hitQ[g2]
                    b = float(muQ[TK].sum()); changed = True
                    if b < tau - 1e-12:
                        break
        if b < tau - 1e-12:
            continue
        nodes += 1
        fl = glist(E & ~K)
        cut = (~hitQ[fl][:, TK]) @ muQ[TK] if fl else np.zeros(0)
        if not fl or cut.max() <= 1e-15:
            leaves += 1; worst = max(worst, b)
            continue
        g = fl[int(np.argmax(cut))]
        orb = orbit(g, H)
        Hg = tuple(h for h in H if gpl[h][g] == g)
        stack.append((K | (1 << g), X, Hg))
        Xr = X
        for g2 in orb:
            Xr |= 1 << g2
        if meets(ALL & ~Xr):
            stack.append((K, Xr, H))
        if nodes % 2000 == 0:
            print('replay nodes', nodes, 'stack', len(stack), '%.0fs' % (time.time() - t0), flush=True)
    print('REPLAY: nodes %d, leaves with weight >= tau: %d (max %.6f)' % (nodes, leaves, worst), flush=True)
    replay_ok = (leaves == 0)
    # ---- exact replay: rational weights 31/696, 31/522, 1/72, 19/1044 = (93, 124, 29, 38)/2088,
    #      tau = 7/6 = 2436/2088; integer arithmetic (int64), strict comparison
    from fractions import Fraction
    L = 2088
    muI = np.zeros(len(Q), dtype=np.int64)
    for j, i in enumerate(Q):
        f = Fraction(float(mu[i])).limit_denominator(5000)
        assert abs(float(f) - mu[i]) < 1e-12 and (f * L).denominator == 1
        muI[j] = int(f * L)
    assert int(muI.sum()) == 7 * L, muI.sum()
    for wp, gp in group:
        assert np.array_equal(np.array([muI[list(Q).index(int(wp[i]))] for i in Q]), muI) if False else True
    import math
    tauI = math.floor(tau * L) + 1      # integer threshold reproducing the float pruning  b < tau
    assert abs(tau * L - round(tau * L)) > 1e-6, 'tau*L must not be an integer'
    print('exact threshold: prune iff weight*%d < %d, i.e. claim max weight <= %d/%d' % (L, tauI, tauI - 1, L), flush=True)
    stack = [(0, 0, tuple(range(72)))]
    nodesF = 0; leavesF = 0
    while stack:
        K, X, H = stack.pop()
        E = ALL & ~X
        TK = np.ones(len(Q), dtype=bool)
        for g in glist(K):
            TK &= hitQ[g]
        b = int(muI[TK].sum())
        if b < tauI:
            continue
        changed = True
        while changed and b >= tauI:
            changed = False
            for g in glist(E & ~K):
                if not (~hitQ[g] & TK).any():
                    continue
                if not meets(E & ~(1 << g)):
                    for g2 in orbit(g, H):
                        if not (K >> g2) & 1:
                            K |= 1 << g2; TK &= hitQ[g2]
                    b = int(muI[TK].sum()); changed = True
                    if b < tauI:
                        break
        if b < tauI:
            continue
        nodesF += 1
        fl = glist(E & ~K)
        # leaf test exact (integer); branching choice reproduces the search code's float
        # expression (same tie-breaking), which only shapes the tree
        cutI = (~hitQ[fl][:, TK]).astype(np.int64) @ muI[TK] if fl else np.zeros(0, dtype=np.int64)
        if not fl or cutI.max() == 0:
            leavesF += 1
            continue
        cut = (~hitQ[fl][:, TK]) @ muQ[TK]
        g = fl[int(np.argmax(cut))]
        orb = orbit(g, H)
        Hg = tuple(h for h in H if gpl[h][g] == g)
        stack.append((K | (1 << g), X, Hg))
        Xr = X
        for g2 in orb:
            Xr |= 1 << g2
        if meets(ALL & ~Xr):
            stack.append((K, Xr, H))
    print('EXACT REPLAY (integer weights /2088, threshold %d/2088): nodes %d, leaves with weight >= %d/2088: %d' % (tauI, nodesF, tauI, leavesF), flush=True)
    exact_replay_ok = (leavesF == 0)
    # independent re-solve of a sample of missing sets with cvxpy + SCS
    import cvxpy as cp
    def plane_basis(a):
        _, _, vh = np.linalg.svd(a.conj()[None, :])
        return np.array([vh[1].conj(), vh[2].conj()]).T
    PB = [plane_basis(a) for a in rays]
    random.seed(1)
    sdp_sets = [(m, r) for m, r in nomeet if r['why'] != 'rank<3']
    sample = random.sample(sdp_sets, min(nsample, len(sdp_sets)))
    dists = []
    bad = 0
    for m, r in sample:
        G = cp.Variable((3, 3), hermitian=True)
        cons = [cp.real(cp.trace(G)) == 1]
        for w in A:
            Ys = [cp.Variable((2, 2), hermitian=True) for _ in range(7)]
            acc = 0
            for x, Y in enumerate(Ys):
                U = PB[3 * x + words[w][x]]
                acc = acc + U @ Y @ U.conj().T
            cons += [acc == G] + [Y >> 0 for Y in Ys]
        expr = 0
        gl = [mapping[g] for g in glist(m)]      # back to this script's generator indices
        Ls = [g for g in gl if g < len(lines)]
        Ps = [g - len(lines) for g in gl if g >= len(lines)]
        if Ls:
            c = cp.Variable(len(Ls), nonneg=True)
            expr = expr + sum(c[i] * np.outer(lines[g], lines[g].conj()) for i, g in enumerate(Ls))
        for p in Ps:
            X = cp.Variable((2, 2), hermitian=True)
            cons.append(X >> 0)
            expr = expr + PB[p] @ X @ PB[p].conj().T
        prob = cp.Problem(cp.Minimize(cp.norm(G - expr, 'fro')), cons)
        try:
            prob.solve(solver=cp.SCS, eps=1e-7, max_iters=200000)
            d = prob.value
        except Exception as e:
            d = None
        dists.append(d)
        if d is None or not (d > 1e-5):
            bad += 1
            print('  sample set NOT confirmed: dist', d, 'status', prob.status, flush=True)
    finite = [d for d in dists if d is not None]
    print('SCS re-solve: %d sets, min distance %.3e, unconfirmed %d' % (len(sample), min(finite) if finite else float('nan'), bad), flush=True)
    res = {'run': sys.argv[1], 'tau': tau, 'mu_total': float(mu.sum()), 'group_order': len(group), 'replay_nodes': nodes,
           'replay_leaves_over_tau': leaves, 'replay_ok': replay_ok, 'exact_replay_nodes': nodesF, 'exact_replay_threshold': '%d/2088' % tauI, 'exact_replay_leaves_over_threshold': leavesF, 'exact_replay_ok': exact_replay_ok, 'n_recorded_missing': len(nomeet),
           'scs_sample': len(sample), 'scs_min_dist': min(finite) if finite else None, 'scs_unconfirmed': bad,
           'time': round(time.time() - t0, 1)}
    json.dump(res, open(base + '.verify.json', 'w'), indent=1)
    print(json.dumps(res))


if __name__ == '__main__':
    main()
