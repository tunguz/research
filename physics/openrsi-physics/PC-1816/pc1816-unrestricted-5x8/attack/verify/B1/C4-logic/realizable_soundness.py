#!/usr/bin/env python3
"""C4 audit: soundness stress test of followup/check_metric_power_cores.py on
EXACTLY realizable configurations (Gaussian-integer arithmetic, no floats).

For each generated configuration (K Hermitian positive definite with
Gaussian-integer entries; Alice steered vectors x_(s,i) Gaussian-integer,
pairwise K-orthogonal inside each setting) we take as input edges ALL
cross-setting pairs with x_a^* x_b = 0 exactly, then
  * run Astra's find_obstruction (source loaded verbatim from the followup
    folder; only its final `return None` is patched to return the fact sets),
  * run the independent re-implementation indep_closure.closure,
in --allow-coincident mode always and in distinct-ray mode when all 3P rays are
pairwise non-proportional.  A sound checker must return no contradiction, and
EVERY derived fact must hold in the realization:
  O(a,b,m): x_a^* K^m x_b == 0,   P(a,b,k): x_a parallel to K^k x_b.
Negative powers use adj(K) = det(K) K^-1 (det > 0), exact.

Usage: realizable_soundness.py N_PER_FAMILY SEED OUT_JSON
"""
import json
import random
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
FOLLOWUP = HERE.parents[3] / 'followup'
sys.path.insert(0, str(HERE))
import indep_closure  # noqa: E402

# ---------- load Astra's function verbatim, patch only the final return ----------
src = (FOLLOWUP / 'check_metric_power_cores.py').read_text()
start = src.index('def find_obstruction')
end = src.index('def main')
fsrc = src[start:end]
assert fsrc.count('            return None\n') == 1
fsrc = fsrc.replace('            return None\n',
                    "            return {'rule': None, 'orthogonal': orthogonal, 'parallel': parallel}\n")
ns = {}
exec('from collections import defaultdict\nfrom itertools import combinations, product\n' + fsrc, ns)
astra_find = ns['find_obstruction']

# ---------- Gaussian integer arithmetic: (re, im) tuples ----------
def gadd(x, y): return (x[0] + y[0], x[1] + y[1])
def gsub(x, y): return (x[0] - y[0], x[1] - y[1])
def gmul(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def gconj(x): return (x[0], -x[1])
Z = (0, 0)

def vconj(v): return [gconj(t) for t in v]
def cross(a, b):
    return [gsub(gmul(a[1], b[2]), gmul(a[2], b[1])),
            gsub(gmul(a[2], b[0]), gmul(a[0], b[2])),
            gsub(gmul(a[0], b[1]), gmul(a[1], b[0]))]
def iszero(v): return all(t == Z for t in v)
def herm(a, b):  # a^* b
    s = Z
    for x, y in zip(a, b):
        s = gadd(s, gmul(gconj(x), y))
    return s
def matvec(M, v):
    return [gadd(gadd(gmul(M[i][0], v[0]), gmul(M[i][1], v[1])), gmul(M[i][2], v[2])) for i in range(3)]
def matmul(A, B):
    return [[gadd(gadd(gmul(A[i][0], B[0][j]), gmul(A[i][1], B[1][j])), gmul(A[i][2], B[2][j]))
             for j in range(3)] for i in range(3)]
def reduce_vec(v):
    from math import gcd
    g = 0
    for t in v:
        g = gcd(g, abs(t[0])); g = gcd(g, abs(t[1]))
    if g > 1:
        v = [(t[0] // g, t[1] // g) for t in v]
    return v
def adjugate(M):
    def m2(r1, r2, c1, c2):
        return gsub(gmul(M[r1][c1], M[r2][c2]), gmul(M[r1][c2], M[r2][c1]))
    C = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            rows = [r for r in range(3) if r != i]
            cols = [c for c in range(3) if c != j]
            v = m2(rows[0], rows[1], cols[0], cols[1])
            if (i + j) % 2:
                v = (-v[0], -v[1])
            C[i][j] = v
    return [[C[j][i] for j in range(3)] for i in range(3)]  # transpose of cofactor matrix

def ident():
    return [[(1, 0) if i == j else Z for j in range(3)] for i in range(3)]

def powers(K, L):
    A = adjugate(K)
    out = {0: ident()}
    for m in range(1, L + 1):
        out[m] = matmul(out[m - 1], K)
        out[-m] = matmul(out[-(m - 1)], A)
    return out

def is_pd_hermitian(K):
    # Hermitian check and Sylvester criterion (leading minors > 0), exact
    for i in range(3):
        for j in range(3):
            if K[i][j] != gconj(K[j][i]):
                return False
    d1 = K[0][0][0]
    d2 = gsub(gmul(K[0][0], K[1][1]), gmul(K[0][1], K[1][0]))
    A = adjugate(K)
    d3 = gadd(gadd(gmul(K[0][0], A[0][0]), gmul(K[0][1], A[1][0])), gmul(K[0][2], A[2][0]))
    return d1 > 0 and d2[1] == 0 and d2[0] > 0 and d3[1] == 0 and d3[0] > 0

# ---------- configuration generators ----------
def rand_gi(rng, r): return (rng.randint(-r, r), rng.randint(-r, r))
def rand_vec(rng, r, real=False):
    while True:
        v = [(rng.randint(-r, r), 0 if real else rng.randint(-r, r)) for _ in range(3)]
        if not iszero(v):
            return v

def rand_K(rng, kind):
    if kind == 'I':
        return ident()
    if kind == 'diag':
        ds = rng.sample(range(1, 12), 3)
        return [[(ds[i], 0) if i == j else Z for j in range(3)] for i in range(3)]
    while True:
        A = [[rand_gi(rng, 2) for _ in range(3)] for _ in range(3)]
        Ah = [[gconj(A[j][i]) for j in range(3)] for i in range(3)]
        K = matmul(Ah, A)
        c = rng.randint(1, 3)
        for i in range(3):
            K[i][i] = gadd(K[i][i], (c, 0))
        if is_pd_hermitian(K):
            return K

def basis_from(u1, K, r_vec):
    """K-orthogonal basis {u1, u2, u3} with u2 also orthogonal (Hermitian) to r_vec."""
    Ku1 = matvec(K, u1)
    u2 = vconj(cross(Ku1, r_vec))
    if iszero(u2):
        return None
    u3 = vconj(cross(Ku1, matvec(K, u2)))
    if iszero(u3):
        return None
    return [reduce_vec(u1), reduce_vec(u2), reduce_vec(u3)]

def gen_config(rng, P, kind, allow_coinc):
    K = rand_K(rng, kind)
    settings = []
    tries = 0
    while len(settings) < P and tries < 200:
        tries += 1
        prev = [v for s in settings for v in s]
        mode = rng.random()
        if kind == 'diag' and mode < 0.15:
            # setting containing a K eigenvector (standard basis vector)
            i = rng.randrange(3)
            e = [Z, Z, Z]; e[i] = (1, 0)
            u1 = e
        elif len(prev) >= 2 and mode < 0.75:
            b, c = rng.sample(prev, 2)
            if rng.random() < 0.2:
                c = matvec(K, c)  # u1 orthogonal to b and K-orthogonal to c
            u1 = vconj(cross(b, c))
            if iszero(u1):
                continue
        elif allow_coinc and prev and mode < 0.9:
            u1 = list(rng.choice(prev))  # deliberately coincident ray
        else:
            u1 = rand_vec(rng, 2, real=(kind == 'I'))
        r_vec = rng.choice(prev) if (prev and rng.random() < 0.8) else rand_vec(rng, 2)
        B = basis_from(u1, K, r_vec)
        if B is None:
            continue
        settings.append(B)
    if len(settings) < P:
        return None
    return K, settings

def int_bases_KI(maxc=2):
    """All orthogonal bases of real primitive integer vectors with entries in [-maxc, maxc] (K = I)."""
    from math import gcd
    vecs = []
    seen = set()
    for x in range(-maxc, maxc + 1):
        for y in range(-maxc, maxc + 1):
            for z in range(-maxc, maxc + 1):
                if (x, y, z) == (0, 0, 0):
                    continue
                if gcd(gcd(abs(x), abs(y)), abs(z)) != 1:
                    continue
                key = max((x, y, z), (-x, -y, -z))
                if key in seen:
                    continue
                seen.add(key); vecs.append(key)
    dot = lambda a, b: a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
    bases = set()
    for i, a in enumerate(vecs):
        for j in range(i + 1, len(vecs)):
            b = vecs[j]
            if dot(a, b):
                continue
            for k in range(j + 1, len(vecs)):
                c = vecs[k]
                if dot(a, c) == 0 and dot(b, c) == 0:
                    bases.add((a, b, c))
    return sorted(bases)

# ---------- checking ----------
def all_distinct(vs):
    for i in range(len(vs)):
        for j in range(i + 1, len(vs)):
            if iszero(cross(vs[i], vs[j])):
                return False
    return True

def check_config(K, settings, L=4):
    P = len(settings)
    X = {(s, i): settings[s][i] for s in range(P) for i in range(3)}
    # sanity: within-setting K-orthogonality, nonzero
    for s in range(P):
        for i in range(3):
            assert not iszero(X[(s, i)])
            for j in range(i + 1, 3):
                assert herm(X[(s, i)], matvec(K, X[(s, j)])) == Z
    edges = []
    for a in X:
        for b in X:
            if a < b and a[0] != b[0] and herm(X[a], X[b]) == Z:
                edges.append([list(a), list(b)])
    Kp = powers(K, L)
    def trueO(a, b, m): return herm(X[a], matvec(Kp[m], X[b])) == Z
    def trueP(a, b, k): return iszero(cross(X[a], matvec(Kp[k], X[b])))
    distinct = all_distinct(list(X.values()))
    out = {'P': P, 'edges': len(edges), 'distinct': distinct, 'runs': []}
    modes = [False] + ([True] if distinct else [])
    for dmode in modes:
        # Astra
        r = astra_find(P, edges, L, dmode)
        rec = {'distinct_mode': dmode}
        if r['rule'] is not None:
            rec['astra_contradiction'] = str(r)
            rec['astra_ok'] = False
        else:
            bad = []
            nO = nP = nontriv = 0
            for (a, b), ms in r['orthogonal'].items():
                for m in ms:
                    nO += 1
                    if not trueO(a, b, m):
                        bad.append(('O', a, b, m))
            for (a, b), ks in r['parallel'].items():
                for k in ks:
                    nP += 1
                    if a != b or k != 0:
                        nontriv += 1
                    if not trueP(a, b, k):
                        bad.append(('P', a, b, k))
            rec.update(astra_ok=not bad, astra_bad=[str(t) for t in bad[:5]],
                       astra_O=nO, astra_P=nP, astra_P_nontrivial=nontriv)
        # independent re-implementation
        c, O, Pa, _ = indep_closure.closure(P, edges, L, dmode)
        if c is not None:
            rec['indep_contradiction'] = str(c); rec['indep_ok'] = False
        else:
            bad = [k for k in O if not trueO(*k)] + [k for k in Pa if not trueP(*k)]
            rec.update(indep_ok=not bad, indep_bad=[str(t) for t in bad[:5]],
                       indep_O=len(O), indep_P=len(Pa))
        out['runs'].append(rec)
    return out


def main():
    n = int(sys.argv[1]); seed = int(sys.argv[2]); outp = sys.argv[3]
    rng = random.Random(seed)
    results = []
    stats = {'configs': 0, 'runs': 0, 'astra_fail': 0, 'indep_fail': 0,
             'distinct_configs': 0, 'max_edges': 0, 'runs_with_nontrivial_P': 0,
             'max_nontrivial_P': 0, 'by_family': {}}
    families = []
    # family A: K = I, integer orthogonal bases (rich orthogonality graphs)
    KI_bases = int_bases_KI(2)
    for P in (4, 5, 6):
        for disjoint in (False, True):
            for _ in range(n):
                best = None
                for _t in range(60):
                    Bs = rng.sample(KI_bases, P)
                    if disjoint and len({v for B in Bs for v in B}) < 3 * P:
                        continue
                    settings = [[[(c, 0) for c in v] for v in B] for B in Bs]
                    ne = sum(1 for s in range(P) for t in range(s + 1, P) for u in settings[s] for v in settings[t]
                             if herm(u, v) == Z)
                    if best is None or ne > best[0]:
                        best = (ne, settings)
                if best is not None:
                    families.append(('KI_lib_P%d_%s' % (P, 'disjoint' if disjoint else 'any'), ident(), best[1]))
    # family B/C/D: generic Hermitian K, diagonal K, K = I constructive; with and without coincidences
    for kind in ('gen', 'diag', 'I'):
        for P in (3, 4, 5):
            for coinc in (False, True):
                for _ in range(n):
                    cfg = gen_config(rng, P, kind, coinc)
                    if cfg is None:
                        continue
                    families.append(('%s_P%d_%s' % (kind, P, 'coinc' if coinc else 'nocoinc'),) + cfg)
    for fam, K, settings in families:
        res = check_config(K, settings)
        stats['configs'] += 1
        stats['distinct_configs'] += res['distinct']
        stats['max_edges'] = max(stats['max_edges'], res['edges'])
        f = stats['by_family'].setdefault(fam, {'configs': 0, 'mean_edges': 0.0, 'fails': 0, 'distinct': 0,
                                                'nontrivP_runs': 0})
        f['configs'] += 1; f['mean_edges'] += res['edges']; f['distinct'] += res['distinct']
        for rec in res['runs']:
            stats['runs'] += 1
            if not rec.get('astra_ok'):
                stats['astra_fail'] += 1; f['fails'] += 1
                results.append({'family': fam, 'K': K, 'settings': settings, 'rec': rec})
            if not rec.get('indep_ok'):
                stats['indep_fail'] += 1; f['fails'] += 1
                results.append({'family': fam, 'K': K, 'settings': settings, 'rec': rec})
            nt = rec.get('astra_P_nontrivial', 0)
            if nt:
                stats['runs_with_nontrivial_P'] += 1; f['nontrivP_runs'] += 1
            stats['max_nontrivial_P'] = max(stats['max_nontrivial_P'], nt)
    for f in stats['by_family'].values():
        f['mean_edges'] = round(f['mean_edges'] / max(1, f['configs']), 2)
    json.dump({'stats': stats, 'failures': results[:20]}, open(outp, 'w'), indent=1)
    print(json.dumps(stats, indent=1))


if __name__ == '__main__':
    main()
