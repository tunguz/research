#!/usr/bin/env python3
"""Independent cross-check (own closure code, no B1 engine) of the 2-case expansion refutation of
sat_witness_P5B8_d.json witness 1, plus a numerical sanity check of the expansion identity."""
import itertools, json, os, sys
import numpy as np
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))

def closure(P, edges, extra, L=4, distinct=False):
    V = [(x, i) for x in range(P) for i in range(3)]
    Z, Q = {}, {}
    class Contra(Exception): pass
    def addZ(a, b, m):
        if abs(m) > L: return False
        if a == b: raise Contra('self-orthogonal')
        s = Z.setdefault((a, b), set())
        if m in s: return False
        s.add(m); Z.setdefault((b, a), set()).add(m); return True
    def addQ(a, b, k):
        if abs(k) > L or (a == b and k == 0): return False
        s = Q.setdefault((a, b), set())
        if k in s: return False
        s.add(k); Q.setdefault((b, a), set()).add(-k)
        if distinct and a != b and k == 0 and a[0] != b[0]: raise Contra('distinct')
        if a == b:
            for kk in range(1, L + 1):
                s.add(kk); s.add(-kk)
        return True
    try:
        for x in range(P):
            for i, j in itertools.combinations(range(3), 2): addZ((x, i), (x, j), 1)
        for u, v in edges: addZ(u, v, 0)
        for a, b, m in extra: addZ(a, b, m)
        while True:
            ch = False
            for (a, b), ks in list(Q.items()):
                if a != b and ks and Z.get((a, b)): raise Contra('positivity')
            for (a, b), ks in list(Q.items()):
                for k in list(ks):
                    for (b2, d), qs in list(Z.items()):
                        if b2 != b: continue
                        for q in list(qs):
                            if d == a:
                                if abs(q - k) <= L: raise Contra('positivity')
                                continue
                            ch |= addZ(a, d, q - k)
                    for (b2, d), ls in list(Q.items()):
                        if b2 != b: continue
                        for l in list(ls):
                            if d == a and k + l == 0: continue
                            ch |= addQ(a, d, k + l)
            for b, c in itertools.combinations(V, 2):
                ind = bool(Z.get((b, c)))
                hits = {}
                for a in V:
                    if a in (b, c): continue
                    for m in Z.get((a, b), ()):
                        for n in Z.get((a, c), ()):
                            hits.setdefault(n - m, []).append((a, m))
                for j, hs in hits.items():
                    if not (ind or b[0] == c[0] or (distinct and j == 0)) or len(hs) < 2: continue
                    for (a, m), (d, p) in itertools.combinations(hs, 2):
                        if a == d and m == p: continue
                        ch |= addQ(a, d, p - m)
            if not ch: return None, Z
    except Contra as e:
        return str(e), Z

d = json.load(open(os.path.join(ROOT, 'round2', 'steered', 'exact5x8', 'sat_witness_P5B8_d.json')))
edges = [tuple(sorted((tuple(a), tuple(b)))) for a, b in d['witnesses'][1]['cover_edges']]
P = 5
out = {}
c0, Z = closure(P, edges, [])
v, w = (2, 0), (4, 2)
facts = {'v.K^3.X1=0': 3 in Z.get((v, (1, 1)), ()), 'X1.K^-2.w=0': -2 in Z.get(((1, 1), w), ()),
         'v.K^3.X2=0': 3 in Z.get((v, (1, 2)), ()), 'X2.K^-2.w=0': -2 in Z.get(((1, 2), w), ()),
         'v.K^3.X0=0': 3 in Z.get((v, (1, 0)), ()), 'X0.K^-2.w=0': -2 in Z.get(((1, 0), w), ()),
         'edge v-w': tuple(sorted((v, w))) in edges}
out['base'] = {'contradiction': c0, 'facts': facts}
for name, extra in (('branch X0: v.K^3.X0 = 0', [(v, (1, 0), 3)]), ('branch X0: X0.K^-2.w = 0', [((1, 0), w, -2)])):
    c, _ = closure(P, edges, extra)
    out[name] = c
# numerical sanity check of the expansion identity v^* w = sum_i (v^* K^3 X_i)(X_i^* K^-2 w) for a K-orthonormal basis
rng = np.random.default_rng(1)
errs = []
for t in range(200):
    A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    K = A @ A.conj().T + 0.1 * np.eye(3)
    ev, U = np.linalg.eigh(K)
    Kp = lambda r: (U * ev ** r) @ U.conj().T
    M = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    Qm, _ = np.linalg.qr(M)
    X = Kp(-0.5) @ Qm                      # X^* K X = I
    vv = rng.normal(size=3) + 1j * rng.normal(size=3)
    ww = rng.normal(size=3) + 1j * rng.normal(size=3)
    lhs = vv.conj() @ ww
    rhs = sum((vv.conj() @ Kp(3) @ X[:, i]) * (X[:, i].conj() @ Kp(-2) @ ww) for i in range(3))
    errs.append(abs(lhs - rhs) / max(1.0, abs(lhs)))
out['expansion_identity_max_rel_err'] = float(max(errs))
print(json.dumps(out, indent=1))
json.dump(out, open(os.path.join(HERE, 'crosscheck_refutation.json'), 'w'), indent=1)
