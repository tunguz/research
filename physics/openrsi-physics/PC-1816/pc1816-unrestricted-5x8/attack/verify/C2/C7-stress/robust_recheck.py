#!/usr/bin/env python3
"""C7 stress test, numerical part (verifier; imports the track's code read-only).

For selected 7-basis E57 records of results/e57_seven.jsonl:
 (1) REPRODUCE: replay the track's job (same Random(7) word subsets of sizes
     250/400/700, same sub_cg parameters) with an instrumented copy of sub_cg
     that keeps the dual weights mu at the iteration that produced the bound;
     compare with the stored lb.
 (2) ROBUST W: recompute W = max mu(T) over POVM-excludable T by the same
     branch and bound, but with a cone that prunes ONLY when infeasibility of
     I in cone(E) is certified by an explicit separating Hermitian H
     (tr H < 0, v^H v >= 0 on eligible special lines, U^H U >= 0 on eligible
     planes), checked in float64 after the shift H + eps*I.  Every other
     answer (SDP feasible, SDP error, uncertified) counts as feasible, which can
     only raise W.  robust_lb = sum(mu) / max(1, W_robust) (sum of the clipped
     duals, not the LP objective).
 (3) UPPER-BOUND SANITY: fractional cover over the explicit projective Bob
     bases (candidate_masks include_free=False, all realizable), over all
     2187 words: lb <= frac POVM cover <= this LP value must hold.
 (4) Separation of the orthogonality tolerance: smallest nonzero
     |<special line, ray>| and |<ray, ray>| (tol 1e-9 must be far below it).
Output: results/robust_recheck.jsonl"""
import argparse, json, os, random, sys, time, warnings
from collections import Counter
warnings.filterwarnings('ignore')
import numpy as np
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)
HERE = os.path.dirname(os.path.abspath(__file__))


def make_robust_cone(C):
    from common import PC
    class RobustCone(PC.Cone):
        def __init__(self, C):
            super().__init__(C, None)
            self.rc = {}
            self.stats = Counter()
            self.worst_cert = -np.inf
        def certify(self, E):
            import cvxpy as cp
            idx = [g for g in range(len(self.masks)) if (E >> g) & 1]
            Ls = [g for g in idx if g < self.nl]
            Ps = [g - self.nl for g in idx if g >= self.nl]
            H = cp.Variable((3, 3), hermitian=True)
            cons = [H << np.eye(3), H >> -np.eye(3)]
            for p in Ps:
                U = self.planes[p]
                cons.append(U.conj().T @ H @ U >> 0)
            for g in Ls:
                v = self.lines[g]
                cons.append(cp.real(v.conj() @ H @ v) >= 0)
            prob = cp.Problem(cp.Minimize(cp.real(cp.trace(H))), cons)
            try:
                prob.solve(solver=cp.CLARABEL)
            except Exception:
                return False
            if H.value is None:
                return False
            Hv = (H.value + H.value.conj().T) / 2
            sl = [float(np.real(self.lines[g].conj() @ Hv @ self.lines[g])) for g in Ls] + \
                 [float(np.linalg.eigvalsh(self.planes[p].conj().T @ Hv @ self.planes[p]).min()) for p in Ps]
            viol = max(0.0, -min(sl)) if sl else 0.0
            tr = float(np.real(np.trace(Hv))) + 3 * (viol + 1e-12)
            self.worst_cert = max(self.worst_cert, tr)
            return tr < -1e-7
        def feasible(self, E):
            if E in self.rc:
                return self.rc[E]
            base = PC.Cone.feasible(self, E)
            if base:
                self.stats['sdp_feasible'] += 1
                self.rc[E] = True
                return True
            if self.certify(E):
                self.stats['certified_infeasible'] += 1
                self.rc[E] = False
                return False
            self.stats['uncertified_treated_feasible'] += 1
            self.rc[E] = True
            return True
    return RobustCone(C)


def sub_cg_instr(C, cone, U, nb, node_limit, max_iter, tl, stop_lb):
    """Copy of hard_configs.sub_cg that also returns mu, tstar, W of the best iteration."""
    from common import maximal_masks, PC
    from cgx import max_weight_feasible_partial, closure_of
    Umask = 0
    for w in U:
        Umask |= 1 << w
    cols = maximal_masks([m & Umask for m in C.candidate_masks(include_free=False)] + [1 << w for w in U])
    pos = {w: i for i, w in enumerate(U)}
    def compress(m):
        out = 0; x = m & Umask
        while x:
            low = x & -x
            out |= 1 << pos[low.bit_length() - 1]
            x ^= low
        return out
    best = (0.0, None, None, None)
    t0 = time.time()
    for it in range(max_iter):
        cc = [compress(c) for c in cols]
        tstar, muU = PC.lp_dual(cc, len(U))
        mu = np.zeros(nb)
        for w, i in pos.items():
            mu[w] = muU[i]
        found, wbest, nodes, complete = max_weight_feasible_partial(C, mu, cone, 1.0, node_limit)
        if complete:
            lb = tstar / max(1.0, wbest)
            if lb > best[0]:
                best = (lb, mu.copy(), tstar, wbest)
        if stop_lb is not None and best[0] > stop_lb + 1e-6:
            break
        if found is None:
            break
        T, E = found
        cols = maximal_masks(cols + [closure_of(E, cone, nb) & Umask])
        if time.time() - t0 > tl:
            break
    return best


def separation(C):
    S = C.special_lines()
    R = C.rays
    vals = []
    for s in S:
        for a in R:
            x = abs(np.vdot(a, s))
            if x > 1e-12:
                vals.append(x)
    rr = []
    for i in range(len(R)):
        for j in range(i + 1, len(R)):
            x = abs(np.vdot(R[i], R[j]))
            if x > 1e-12 and abs(x - 1) > 1e-12:
                rr.append(x)
    tiny_sr = sum(1 for s in S for a in R if 1e-15 < abs(np.vdot(a, s)) < 1e-6)
    return min(vals), min(rr), tiny_sr


def job(arg):
    import warnings
    warnings.filterwarnings('ignore')
    idx, stored_lb, thr = arg
    from common import alice_from, Config, PC, maximal_masks
    rec = {'idx': list(idx), 'stored_lb': stored_lb}
    t = time.time()
    try:
        C = Config(alice_from('e57', idx))
        nb = len(C.words)
        cone = PC.Cone(C, None)
        rng = random.Random(7)
        best = (0.0, None, None, None)
        tries = []
        for us in (250, 400, 700):
            U = sorted(rng.sample(range(nb), us))
            b = sub_cg_instr(C, cone, U, nb, node_limit=200_000, max_iter=150, tl=240, stop_lb=thr)
            tries.append((us, round(b[0], 4)))
            if b[0] > best[0]:
                best = b
            if best[0] > thr + 1e-6:
                break
        rec['replay_tries'] = tries
        rec['replay_lb'] = best[0]
        rec['reproduced'] = abs(best[0] - stored_lb) < 1e-6
        lb, mu, tstar, wbest = best
        if mu is not None:
            mu = np.maximum(mu, 0)
            rec['tstar'] = tstar; rec['sum_mu'] = float(mu.sum()); rec['W_track'] = wbest
            rec['support'] = int((mu > 1e-9).sum())
            from cgx import max_weight_feasible_partial
            rcone = make_robust_cone(C)
            found, W, nodes, complete = max_weight_feasible_partial(C, mu, rcone, 1.0, 3_000_000)
            rec['W_robust'] = W; rec['W_robust_complete'] = complete; rec['W_robust_nodes'] = nodes
            rec['robust_stats'] = dict(rcone.stats)
            rec['worst_certificate_trace'] = rcone.worst_cert
            rec['robust_lb'] = float(mu.sum()) / max(1.0, W) if complete else None
            if found is not None:
                T, E = found
                rec['W_robust_argmax_size'] = len(T)
        # (3) explicit projective fractional cover over all words
        ms = maximal_masks(list(C.candidate_masks(include_free=False)))
        un = (1 << nb) - 1
        for m in ms:
            un &= ~m
        rec['words_without_explicit_projective_mask'] = bin(un).count('1')
        if un == 0:
            t3, _ = PC.lp_dual(ms, nb)
            rec['lp_explicit_projective'] = t3
            rec['consistent_lb_le_lp'] = bool(best[0] <= t3 + 1e-6)
        else:
            rec['lp_explicit_projective'] = None   # some word has no explicit projective excluder
        # (4)
        rec['min_nonzero_line_ray'], rec['min_nonzero_ray_ray'], rec['near_zero_count'] = separation(C)
        rec['err'] = None
    except Exception:
        import traceback
        rec['err'] = traceback.format_exc()[-800:]
    rec['time'] = time.time() - t
    return rec


def _js(o):
    if isinstance(o, (np.bool_,)):
        return bool(o)
    if isinstance(o, np.integer):
        return int(o)
    if isinstance(o, np.floating):
        return float(o)
    return str(o)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--n', type=int, default=10, help='number of lowest-lb records')
    ap.add_argument('--skip', type=int, default=0)
    ap.add_argument('--procs', type=int, default=1)
    ap.add_argument('--sample', type=int, default=0, help='random sample of records outside the 10 lowest')
    ap.add_argument('--seed', type=int, default=20261206)
    ap.add_argument('--out', default=os.path.join(HERE, 'results', 'robust_recheck.jsonl'))
    args = ap.parse_args()
    recs = [json.loads(l) for l in open(os.path.join(SURV, 'results', 'e57_seven.jsonl'))]
    recs.sort(key=lambda r: r['lb'])
    if args.sample:
        rest = recs[10:]          # records other than the 10 lowest
        sel = random.Random(args.seed).sample(rest, args.sample)
    else:
        sel = recs[args.skip:args.skip + args.n]
    done = set()
    if os.path.exists(args.out):
        for l in open(args.out):
            done.add(tuple(json.loads(l)['idx']))
    jobs = [(tuple(r['idx']), r['lb'], 6.0) for r in sel if tuple(r['idx']) not in done]
    print('jobs', len(jobs), flush=True)
    t = time.time()
    if args.procs == 1:
        it = map(job, jobs)
        P = None
    else:
        from multiprocessing import Pool
        P = Pool(args.procs)
        it = P.imap_unordered(job, jobs)
    with open(args.out, 'a') as f:
        for rec in it:
            f.write(json.dumps(rec, default=_js) + '\n'); f.flush()
            print('%.0fs' % (time.time() - t), json.dumps({k: rec.get(k) for k in ('idx', 'stored_lb', 'replay_lb', 'reproduced', 'sum_mu', 'tstar', 'W_track', 'W_robust', 'W_robust_complete', 'robust_lb', 'robust_stats', 'worst_certificate_trace', 'lp_explicit_projective', 'min_nonzero_line_ray', 'err')}, default=_js), flush=True)
    if P:
        P.close()
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
