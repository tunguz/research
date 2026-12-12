#!/usr/bin/env python3
"""Probe: how many of the 90 line generators are Alice rays (perpendiculars of two rays of the
same basis), and what cap the ball certificates would give if those generators were (wrongly)
omitted.  Shows whether a reading 'special line = perpendicular of rays from different settings'
would matter.  Exact integer arithmetic via indep_check_ball helpers."""
import itertools, json, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_check_ball as icb

def run(cert_path, drop_same):
    cert = json.load(open(cert_path))
    U = icb.outcome_vectors()
    bases = [[tuple(icb.cj(x) for x in u) for u in B] for B in U]
    rays = [a for B in bases for a in B]
    bo = [x for x, B in enumerate(bases) for _ in B]
    nr = len(rays)
    lines = []
    for i, j in itertools.combinations(range(nr), 2):
        v = tuple(icb.cj(x) for x in icb.bil_cross(rays[i], rays[j]))
        if not any(icb.parallel(v, w) for w in lines):
            lines.append(v)
    inc = [frozenset(s for s in range(nr) if icb.herm_inner(rays[s], v) == icb.Z0) for v in lines]
    same = [l for l, I in enumerate(inc) if len({bo[s] for s in I}) == 1]
    keep_lines = [l for l in range(len(lines)) if not (drop_same and l in same)]
    tab = [[tuple(icb.from_omega_pair(z) for z in a) for a in B] for B in cert['ray_table']]
    tidx = [[icb.find_ray(rays, a) for a in B] for B in tab]
    words = [frozenset(tidx[x][o] for x, o in enumerate(s)) for s, _ in cert['weighted_words']]
    wts = [int(w) for _, w in cert['weighted_words']]
    nl = len(lines)
    Qs = []
    for a in rays:
        n = icb.herm_inner(a, a)
        Qs.append([[icb.sb((n[0], 0) if i == j else icb.Z0, icb.ml(a[i], icb.cj(a[j]))) for j in range(3)] for i in range(3)])
    masks = []
    for M in cert['separators']:
        K = [[icb.from_omega_pair(M[i][j]) for j in range(3)] for i in range(3)]
        m = 0
        for l in keep_lines:
            v = lines[l]
            Kv = [icb.ad(icb.ad(icb.ml(K[i][0], v[0]), icb.ml(K[i][1], v[1])), icb.ml(K[i][2], v[2])) for i in range(3)]
            if icb.herm_inner(v, Kv)[0] >= 0:
                m |= 1 << l
        for p, Q in enumerate(Qs):
            if icb.psd_minors(icb.matmul(icb.matmul(Q, K), Q)):
                m |= 1 << (nl + p)
        masks.append(m)
    elig = []
    for w in words:
        e = 0
        for l in keep_lines:
            if inc[l] & w:
                e |= 1 << l
        for s in w:
            e |= 1 << (nl + s)
        elig.append(e)
    ALL = 0
    for l in keep_lines:
        ALL |= 1 << l
    for s in range(nr):
        ALL |= 1 << (nl + s)
    best = [0]
    def sep(E):
        return any(E & ~m == 0 for m in masks)
    def dfs(st, E, wt):
        for i in range(st, len(words)):
            E2 = E & elig[i]
            if sep(E2):
                continue
            best[0] = max(best[0], wt + wts[i])
            dfs(i + 1, E2, wt + wts[i])
    dfs(0, ALL, 0)
    return {'cert': os.path.basename(cert_path), 'drop_same_basis_lines': drop_same, 'same_basis_lines': len(same),
            'cap': best[0], 'total': sum(wts), '6cap<total': 6 * best[0] < sum(wts)}

if __name__ == '__main__':
    C = sys.argv[1]
    for r in ['006', '008', '010']:
        for d in (False, True):
            print(json.dumps(run(os.path.join(C, 'ball_r%s.json' % r), d)), flush=True)
