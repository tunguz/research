#!/usr/bin/env python3
"""Independent robust Farley bound (own code, own formulation).

Outer approximation W_S = {G : tr G = 1, G + eps I in K(w) for w in S} with S a
subset of the words (so W is contained in W_S for every S, no numerical cuts).
Pricing: complete DFS for U = max mu(T) over word sets T such that some G in W_S
has G + eps I in C(T) (eps <= tol, one joint SDP per signature).  Bound
sum(mu)/max(1,U) is then a lower bound on the fractional POVM cover at EVERY
G in W.  Lazy words: the witness G of the best T is tested against all words;
violated words are added to S.  Columns are extended at witnesses lying in W.
NUMERICAL (Clarabel; 2x2 blocks via real 4x4 PSD embedding)."""
import os, sys, json, time
import numpy as np, scipy.sparse as sp, clarabel
from mylib import Cfg, PointOracle, DistOracle, column_generation, master, extend, price, bits, hv, hm, SVEC4

HERE = os.path.dirname(os.path.abspath(__file__))


class JointOracle:
    def __init__(self, cfg, S, tol=1e-7):
        self.cfg, self.S, self.tol = cfg, list(S), tol
        self.cache, self.ncalls = {}, 0

    def solve(self, Lm, Am):
        cfg = self.cfg
        Ls, As = bits(Lm), bits(Am)
        k, j, m, nS = len(Ls), len(As), cfg.m, len(self.S)
        nv = 10 + k + 4 * j + 4 * m * nS
        Ar, Ac, Av, b = [], [], [], []
        hI = hv(np.eye(3))
        r0 = 0
        # T-cone: sum c g + sum M q - G - eps I = 0
        for i in range(9):
            Ar.append(r0 + i); Ac.append(i); Av.append(-1.0)
            Ar.append(r0 + i); Ac.append(9); Av.append(-hI[i])
        for q, l in enumerate(Ls):
            g = cfg.gS[l]
            for i in range(9):
                if g[i] != 0:
                    Ar.append(r0 + i); Ac.append(10 + q); Av.append(g[i])
        for q, a in enumerate(As):
            M = cfg.gR[a]
            for i in range(9):
                for jj in range(4):
                    if M[i, jj] != 0:
                        Ar.append(r0 + i); Ac.append(10 + k + 4 * q + jj); Av.append(M[i, jj])
        b += [0.0] * 9
        r0 += 9
        base = 10 + k + 4 * j
        for t, w in enumerate(self.S):
            for x in range(m):
                M = cfg.gR[cfg.wrays[w][x]]
                c0 = base + 4 * (t * m + x)
                for i in range(9):
                    for jj in range(4):
                        if M[i, jj] != 0:
                            Ar.append(r0 + i); Ac.append(c0 + jj); Av.append(M[i, jj])
            for i in range(9):
                Ar.append(r0 + i); Ac.append(i); Av.append(-1.0)
                Ar.append(r0 + i); Ac.append(9); Av.append(-hI[i])
            b += [0.0] * 9
            r0 += 9
        for i in range(3):
            Ar.append(r0); Ac.append(i); Av.append(1.0)
        b.append(1.0)
        r0 += 1
        cones = [clarabel.ZeroConeT(r0)]
        for t in range(1 + k):
            Ar.append(r0 + t); Ac.append(9 + t); Av.append(-1.0)
        b += [0.0] * (1 + k)
        r0 += 1 + k
        cones.append(clarabel.NonnegativeConeT(1 + k))
        nblk = j + m * nS
        for t in range(nblk):
            c0 = 10 + k + 4 * t
            for i in range(10):
                for jj in range(4):
                    if SVEC4[i, jj] != 0:
                        Ar.append(r0 + i); Ac.append(c0 + jj); Av.append(-SVEC4[i, jj])
            b += [0.0] * 10
            r0 += 10
            cones.append(clarabel.PSDTriangleConeT(4))
        A = sp.csc_matrix((Av, (Ar, Ac)), shape=(r0, nv))
        q = np.zeros(nv); q[9] = 1.0
        st = clarabel.DefaultSettings(); st.verbose = False
        st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10
        sol = clarabel.DefaultSolver(sp.csc_matrix((nv, nv)), q, A, np.array(b), cones, st).solve()
        s = str(sol.status)
        if 'Infeasible' in s:
            return np.inf, None
        try:
            e = max(0.0, sol.x[9])
        except Exception:
            return np.inf, None
        if not np.isfinite(e):
            return np.inf, None
        return e, hm(np.array(sol.x[:9]))

    def feas_sig(self, Lm, Am):
        key = (Lm, Am)
        r = self.cache.get(key)
        if r is None:
            self.ncalls += 1
            e, _ = self.solve(Lm, Am)
            r = e <= self.tol
            self.cache[key] = r
        return r


def master_central(cols, nb, K=24, seed=0):
    """Optimal master value, and the AVERAGE of K optimal vertex duals obtained with random
    secondary objectives (still an optimal dual: the optimal face is convex)."""
    from scipy.optimize import linprog
    val, mu0, x = master(cols, nb)
    nc = len(cols)
    rows, cidx = [], []
    for c, T in enumerate(cols):
        for w in T:
            rows.append(c); cidx.append(w)
    A = sp.csr_matrix((np.ones(len(rows)), (rows, cidx)), shape=(nc, nb))
    A2 = sp.vstack([A, sp.csr_matrix(-np.ones((1, nb)))]).tocsr()
    b2 = np.concatenate([np.ones(nc), [-(val - 1e-9)]])
    rng = np.random.default_rng(seed)
    acc = np.zeros(nb); n = 0
    for k in range(K):
        r = rng.random(nb)
        res = linprog(-r, A_ub=A2, b_ub=b2, bounds=(0, None), method='highs')
        if res.status == 0:
            acc += np.maximum(res.x, 0); n += 1
    mu = acc / n if n else mu0
    # rescale defensively so that every column has weight <= 1 (keeps the dual feasible)
    colmax = max(float(mu[list(T)].sum()) for T in cols)
    if colmax > 1:
        mu = mu / colmax
    return val, mu, x


def word_viol(cfg, G, tol=1e-7):
    o = PointOracle(cfg, G)
    out = []
    for w in range(cfg.nb):
        e = cfg.member_eps(o.Gh, cfg.wL[w], cfg.wA[w])
        if e > tol:
            out.append((e, w))
    out.sort(reverse=True)
    return out


def main():
    lib = sys.argv[1]; idx = [int(t) for t in sys.argv[2].split(',')]; secs = float(sys.argv[3])
    T = 44 // len(idx)
    cfg = Cfg(lib, idx)
    t0 = time.time()
    tag = '%s_%s' % (lib, '-'.join(map(str, idx)))
    log = open(os.path.join(HERE, 'robust_own_%s.log' % tag), 'w')
    # extreme points of W from my own classification
    cls = None
    for line in open(os.path.join(HERE, 'classify72.jsonl')):
        r = json.loads(line)
        if r['lib'] == lib and r['idx'] == idx:
            cls = r
    if cls is None:
        from wmodel import WModel, gellmann
        wt = WModel(cfg, with_t=True)
        st, lmin, Gl = wt.max_lmin()
        wm = WModel(cfg)
        pts = []
        for D in gellmann():
            for sgn in (1, -1):
                s_, v_, G_ = wm.support(sgn * D)
                pts.append(None if G_ is None else [[[z.real, z.imag] for z in row] for row in G_])
        cls = {'max_lmin': lmin, 'G_lmin': [[[z.real, z.imag] for z in row] for row in Gl], 'support_points': pts}
        with open(os.path.join(HERE, 'robust_own_supports.jsonl'), 'a') as f:
            f.write(json.dumps({'lib': lib, 'idx': idx, **cls}) + '\n')
    tom = lambda P: np.array([[complex(*z) for z in row] for row in P])
    centre = np.eye(3) / 3 if cls['max_lmin'] > 1 / 3 - 1e-6 else tom(cls['G_lmin'])
    # initial S: words violated at points pushed slightly outward from the extreme points
    S = []
    for P in cls['support_points']:
        if P is None:
            continue
        G = tom(P)
        Gout = G + 0.05 * (G - centre)
        for e, w in word_viol(cfg, Gout)[:4]:
            if w not in S:
                S.append(w)
    print('initial |S|', len(S), round(time.time() - t0, 1), file=log, flush=True)
    # seed columns: CG at the centre
    oc = PointOracle(cfg, centre) if cls['max_lmin'] > 1 / 3 - 1e-6 else DistOracle(cfg, centre, tol=1e-6)
    rc = column_generation(oc, seconds=60, price_seconds=60)
    cols = list(rc['_cols'])
    seen = set(cols)
    jo = JointOracle(cfg, S)
    best_lb, hist = 0.0, []
    out = {'lib': lib, 'idx': idx, 'T': T, 'centre_cover': rc.get('lp_upper'), 'centre_converged': rc.get('converged')}
    settled = False
    while time.time() - t0 < secs:
        val, mu, x = master_central(cols, cfg.nb, seed=len(hist))
        U, bestT, found, exact, nodes = price(jo, mu, t0 + secs, collect=30)
        lb = float(mu.sum() / max(1.0, U)) if exact else None
        if lb is not None:
            best_lb = max(best_lb, lb)
        rec = {'lp': val, 'U': U, 'exact': exact, 'lb': lb, 'best_lb': best_lb, 'nS': len(jo.S),
               'ncols': len(cols), 'nodes': nodes, 'sdp': jo.ncalls, 't': round(time.time() - t0, 1)}
        hist.append(rec)
        print(rec, file=log, flush=True)
        if best_lb > T + 1e-6:
            settled = True
            break
        if exact and U <= 1 + 1e-7:
            best_lb = max(best_lb, val)
            settled = best_lb > T + 1e-6
            break
        if not bestT:
            break
        e, Gw = jo.solve(*cfg.sig(bestT))
        if Gw is None:
            break
        Gw = (Gw + Gw.conj().T) / 2
        Gw = Gw / np.trace(Gw).real
        viol = word_viol(cfg, Gw)
        neww = [w for e2, w in viol if w not in jo.S][:20]
        if neww:
            jo.S.extend(neww)
            jo.cache = {}
            continue
        og = DistOracle(cfg, Gw, tol=1e-6)
        added = 0
        for wt, Tf in [(U, tuple(bestT))] + found:
            if not og.feas(list(Tf)):
                continue
            c = tuple(sorted(extend(og, list(Tf))))
            if c not in seen:
                seen.add(c); cols.append(c); added += 1
        if added == 0:
            break
    out.update({'robust_lb_all_W': best_lb, 'settled': settled, 'hist_tail': hist[-3:], 'iters': len(hist),
                'nS': len(jo.S), 'time': round(time.time() - t0, 1)})
    with open(os.path.join(HERE, 'robust_own.jsonl'), 'a') as f:
        f.write(json.dumps(out, default=float) + '\n')
    print(json.dumps(out, default=float))

if __name__ == '__main__':
    main()
