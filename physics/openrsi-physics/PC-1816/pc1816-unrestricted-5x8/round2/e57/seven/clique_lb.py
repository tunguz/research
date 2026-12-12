#!/usr/bin/env python3
"""EXACT lower bounds on the number of Bob settings at G = I from pairwise
incompatible Alice words.

Two words w1, w2 are INCOMPATIBLE if no single Bob POVM excludes both.  A
rank-one effect b b^dag of a setting excluding both must annihilate a ray
a1 of w1 and a ray a2 of w2, so b ~ perp(a1, a2) when a1, a2 are not
parallel, and b in a^perp when a1 = a2 = a.  Hence (Farkas) w1, w2 are
incompatible iff some Hermitian H has tr H < 0, b^dag H b >= 0 for every
b = perp(a1, a2), and H >= 0 on a^perp for every shared ray a.  If k words
are pairwise incompatible, every Bob setting excludes at most one of them,
so at least k Bob settings are needed (fractional cover >= k as well), for
arbitrary Bob POVMs at the maximally entangled state.

Search: incompatibility graph on a pool of words (support of a known dual
vector, if any, plus random words), numerical oracle (fastcone; it errs on
the feasible side, so numerically 'incompatible' pairs are robust); greedy +
branch-and-bound clique search; then each pair of the clique is certified
in exact arithmetic over Q(w) (e57) or Q(i) (gauss2) by rounding a
numerical dual with a margin.
Usage: clique_lb.py JOBS.json OUT.jsonl [procs] [k_target]"""
import itertools
import json
import os
import random
import sys
import time
from fractions import Fraction as F
from multiprocessing import Pool

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, 'attack', 'povm', 'survivors'))
sys.path.insert(0, os.path.join(ROOT, 'search'))


def known_mu():
    """Supports of dual vectors from earlier runs (pass 1, re-exam, round one has none)."""
    out = {}
    for fn in ('lb7_pass1.jsonl', 'reexam.jsonl', 'lb7_pass2.jsonl', 'reexam_r1alive.jsonl'):
        p = os.path.join(HERE, 'results', fn)
        if not os.path.exists(p):
            continue
        for l in open(p):
            r = json.loads(l)
            m = r.get('best_mu_clarabel') or r.get('best_mu')
            if m:
                k = (r['lib'], tuple(r['idx']))
                out.setdefault(k, [])
                out[k].append(sorted(m['mu'], key=lambda t: -t[1]))
    return out


def max_clique(adj, nodes, target, budget=200000):
    """Simple branch and bound (Carraghan-Pardalos style) for a clique in the
    graph adj (dict of sets) restricted to nodes; stops at size >= target."""
    best = []
    cnt = [0]
    nodes = sorted(nodes, key=lambda v: -len(adj[v] & set(nodes)))

    def expand(R, P):
        cnt[0] += 1
        if cnt[0] > budget:
            raise StopIteration
        nonlocal best
        if len(R) > len(best):
            best = list(R)
            if len(best) >= target:
                raise StopIteration
        if len(R) + len(P) <= len(best):
            return
        for v in list(P):
            if len(R) + len(P) <= len(best):
                return
            expand(R + [v], [u for u in P if u in adj[v]])
            P = [u for u in P if u != v]
    try:
        expand([], nodes)
    except StopIteration:
        pass
    return best


# ---------------------------------------------------------------- exact part
def exact_tools(lib):
    if lib == 'e57':
        import exact_dead_words as M
    else:
        import exact_dead_words_qi as M
    return M


def pair_dual_numeric(lines_c, planes_c, margin):
    import numpy as np
    import cvxpy as cp
    H = cp.Variable((3, 3), hermitian=True)
    cons = [H << np.eye(3), H >> -np.eye(3)]
    for v in lines_c:
        cons.append(cp.real(v.conj() @ H @ v) >= margin)
    for a in planes_c:
        _, _, vh = np.linalg.svd(a.conj()[None, :])
        U = np.array([vh[1].conj(), vh[2].conj()]).T
        cons.append(U.conj().T @ H @ U >> margin * np.eye(2))
    p = cp.Problem(cp.Minimize(cp.real(cp.trace(H))), cons)
    try:
        p.solve(solver=cp.CLARABEL)
    except Exception:
        return None
    if p.status not in ('optimal', 'optimal_inaccurate') or p.value is None or p.value > -1e-6:
        return None
    return H.value


def certify_pair(lib, M, r1e, r2e, r1c, r2c):
    """r1e/r2e: exact rays of the two words (lists), r1c/r2c: floats.
    Returns certificate dict or None."""
    import numpy as np
    lines_c, planes_c, lines_e, planes_e = [], [], [], []
    seen = set()
    for (ae, ac) in zip(r1e, r1c):
        for (be, bc) in zip(r2e, r2c):
            ae_f = tuple((F(t[0]), F(t[1])) for t in ae)
            be_f = tuple((F(t[0]), F(t[1])) for t in be)
            cr = M.cross(ae_f, be_f)
            if all(t == (0, 0) for t in cr):          # parallel rays: shared plane
                key = ('p', ae)
                if key not in seen:
                    seen.add(key)
                    planes_c.append(ac); planes_e.append(ae_f)
            else:
                v = tuple(M.conj(t) for t in cr)        # perp(a, b), exact
                vc = np.conj(np.cross(ac, bc))
                vc = vc / np.linalg.norm(vc)
                key = ('l', tuple(np.round(np.abs(vc), 9)), round(float(np.angle(vc[np.argmax(np.abs(vc))])), 6))
                lines_c.append(vc); lines_e.append(v)
    den_list = ((2e-3, 10 ** 6), (5e-4, 10 ** 7), (1e-4, 10 ** 8), (1e-5, 10 ** 9))
    for margin, den in den_list:
        Hn = pair_dual_numeric(lines_c, planes_c, margin)
        if Hn is None:
            continue
        if lib == 'e57':
            def rat(z):
                q = F(round(z.imag / (np.sqrt(3) / 2) * den), den)
                p = F(round((z.real + float(q) / 2) * den), den)
                return (p, q)
            form = M.herm_form
        else:
            def rat(z):
                return (F(round(z.real * den), den), F(round(z.imag * den), den))
            form = M.form
        H = [[None] * 3 for _ in range(3)]
        for i in range(3):
            H[i][i] = (F(round(Hn[i, i].real * den), den), F(0))
            for j in range(i + 1, 3):
                H[i][j] = rat(Hn[i, j])
                H[j][i] = M.conj(H[i][j])
        tr = M.add(M.add(H[0][0], H[1][1]), H[2][2])
        if not (tr[1] == 0 and tr[0] < 0):
            continue
        ok = True
        for v in lines_e:
            q = form(H, v, v)
            if not (q[1] == 0 and q[0] >= 0):
                ok = False
                break
        if ok:
            for a in planes_e:
                b1, b2 = M.perp_basis(a)
                m11 = form(H, b1, b1); m22 = form(H, b2, b2); m12 = form(H, b1, b2)
                if not (m11[1] == 0 and m22[1] == 0):
                    ok = False; break
                det = m11[0] * m22[0] - M.nrm(m12)
                if not (m11[0] >= 0 and m22[0] >= 0 and det >= 0):
                    ok = False; break
        if ok:
            return {'trace': str(tr[0]), 'H': [[[str(H[i][j][0]), str(H[i][j][1])] for j in range(3)] for i in range(3)],
                    'margin': margin, 'den': den, 'n_lines': len(lines_e), 'n_planes': len(planes_e)}
    return None


def job(arg):
    import warnings
    warnings.filterwarnings('ignore')
    import numpy as np
    lib, idx, k_target, mus, pool_size = arg
    t = time.time()
    rec = {'lib': lib, 'idx': list(idx), 'k_target': k_target}
    try:
        from common import alice_from, Config, PC
        import fastcone as FCn
        import library_sweep as LS
        M = exact_tools(lib)
        C = Config(alice_from(lib, idx))
        nb = len(C.words)
        base = PC.Cone(C, None)
        cone = FCn.FastCone(base)
        elig = [0] * nb
        for g, m in enumerate(cone.masks):
            x = m
            while x:
                low = x & -x
                elig[low.bit_length() - 1] |= 1 << g
                x ^= low
        rng = random.Random(31)
        pool = []
        for lst in mus or []:
            for w, v in lst:
                if w not in pool:
                    pool.append(w)
        rest = [w for w in range(nb) if w not in set(pool)]
        rng.shuffle(rest)
        pool = (pool + rest)[:max(pool_size, len(pool))]
        inc_cache = {}

        def incompatible(a, b):
            key = (a, b) if a < b else (b, a)
            if key not in inc_cache:
                E = elig[a] & elig[b]
                inc_cache[key] = (E == 0) or (not cone.feasible(E))
            return inc_cache[key]
        best = []
        # grow the pool in chunks; full adjacency on the current pool
        for size in (min(len(pool), 80), min(len(pool), 200), min(len(pool), pool_size)):
            P = pool[:size]
            adj = {v: set() for v in P}
            for a, b in itertools.combinations(P, 2):
                if incompatible(a, b):
                    adj[a].add(b); adj[b].add(a)
            cl = max_clique(adj, P, k_target)
            if len(cl) > len(best):
                best = cl
            if len(best) >= k_target:
                break
        rec['pool'] = len(pool)
        rec['pairs_tested'] = len(inc_cache)
        rec['clique_numeric'] = [list(C.words[w]) for w in best]
        rec['k_numeric'] = len(best)
        # exact certificates
        LS.init(lib)
        ER = [M.exact_ray(v) for v in LS.RAYS]
        bases = [LS.BASES[b] for b in idx]
        certs = []
        allok = True
        for a, b in itertools.combinations(best, 2):
            w1, w2 = C.words[a], C.words[b]
            r1 = [bases[x][o] for x, o in enumerate(w1)]
            r2 = [bases[x][o] for x, o in enumerate(w2)]
            c = certify_pair(lib, M, [ER[i] for i in r1], [ER[i] for i in r2],
                             [LS.RAYS[i] for i in r1], [LS.RAYS[i] for i in r2])
            if c is None:
                allok = False
                certs.append({'pair': [list(w1), list(w2)], 'certificate': None})
            else:
                certs.append({'pair': [list(w1), list(w2)], 'certificate': c})
        rec['pair_certificates'] = certs
        rec['k_exact'] = len(best) if allok else None
        rec['all_pairs_certified'] = allok
        rec['err'] = None
    except Exception:
        import traceback
        rec['err'] = traceback.format_exc()[-800:]
    rec['time'] = time.time() - t
    return rec


def main():
    jobsf, out = sys.argv[1], sys.argv[2]
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    k_target = int(sys.argv[4]) if len(sys.argv) > 4 else 7
    pool_size = int(sys.argv[5]) if len(sys.argv) > 5 else 300
    jobs = [(l, tuple(i)) for l, i in json.load(open(jobsf))]
    mus = known_mu()
    done = set()
    if os.path.exists(out):
        for line in open(out):
            r = json.loads(line)
            if not r.get('err'):
                done.add((r['lib'], tuple(r['idx'])))
    todo = [(l, i, k_target, mus.get((l, i)), pool_size) for l, i in jobs if (l, i) not in done]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(out, 'a') as f, Pool(procs, maxtasksperchild=10) as P:
        for n, r in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'], 'k_num', r.get('k_numeric'), 'k_exact', r.get('k_exact'),
                  'pairs', r.get('pairs_tested'), '%.0fs' % r['time'], (r.get('err') or '')[:300], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
