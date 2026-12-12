#!/usr/bin/env python3
"""Exact proof (sympy) that I/3 is the only point of W with G33 = 1/3, and that I/3 lies
in K(w0) exactly.

Argument.  Z1 = [[-1,-1,0],[-1,0,0],[0,0,1]] is in K(w0)^* (exact_g33.py), and its group
average is diag(-1/2,-1/2,1).  For G in W with Tr G = 1 and G33 = 1/3:
sum_h <h Z1, G> = 72 (3 G33 - 1)/2 = 0 with every term >= 0, so <Z1, G> = 0 and
<swap Z1, G> = 0.  Write G = sum_x P_x with P_x in PSD(a_x^perp) (G in K(w0)); then
<Z1, P_x> = <C_x, Q_x> = 0 with C_x = compression of Z1 (PSD), so each P_x is a
nonnegative multiple of k_x k_x^* with k_x spanning ker C_x (all kernels are
one-dimensional, checked below).  Every k_x k_x^* has zero (1,2) and (2,3) entries
and equal (1,1) and (3,3) entries, hence G12 = G23 = 0 and G11 = G33.  The same for
swap(w0) and swap(Z1) gives G13 = 0 and G22 = G33.  So G = I/3.
"""
import json, os
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
s3 = sp.sqrt(3)
w = sp.Rational(-1, 2) + s3 / 2 * sp.I
z = sp.Rational(1, 2) + s3 / 2 * sp.I


def ray(x, o):
    if x == 0:
        e = [0, 0, 0]; e[o] = 1
        return sp.Matrix(e)
    b = x - 1
    u = sp.Matrix([1, sp.expand(w ** o), sp.expand(z ** b * w ** (2 * o))])
    return u.conjugate()


def perp(a):
    a1, a2, a3 = list(a)
    if sp.simplify(a1) != 0:
        return sp.Matrix([[sp.conjugate(a2), sp.conjugate(a3)], [-sp.conjugate(a1), 0], [0, -sp.conjugate(a1)]])
    if sp.simplify(a2) != 0:
        return sp.Matrix([[1, 0], [0, sp.conjugate(a3)], [0, -sp.conjugate(a2)]])
    return sp.Matrix([[1, 0], [0, 1], [0, 0]])


def analyse(Z, word, tag):
    gens = []
    rep = []
    for x, o in enumerate(word):
        a = ray(x, o)
        V = perp(a)
        assert sp.simplify((a.H * V)) == sp.zeros(1, 2)
        C = sp.simplify(V.H * Z * V)
        ev_ok = sp.simplify(C[0, 0]) >= 0 and sp.simplify(C[1, 1]) >= 0 and sp.simplify(C.det()) >= 0
        ns = C.nullspace(simplify=True)
        assert len(ns) == 1, (tag, x, ns)
        k = sp.simplify(V * ns[0])
        Pk = sp.simplify(k * k.H / (k.H * k)[0])
        gens.append(Pk)
        rep.append({'ray': [str(c) for c in a], 'compression_psd': bool(ev_ok), 'kernel_dim': len(ns),
                    'kernel_projector': [[str(sp.simplify(Pk[i, j])) for j in range(3)] for i in range(3)]})
    return gens, rep


Z1 = sp.Matrix([[-1, -1, 0], [-1, 0, 0], [0, 0, 1]])
w0 = (0, 0, 0, 0, 0, 0, 0)
Pswap = sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 1]])
Z1s = Pswap * Z1 * Pswap.T
w0s = (1, 0, 0, 0, 0, 0, 0)   # swap(e1)=e2; swap fixes every ray (1,1,c)
# confirm swap maps the rays of w0 onto the rays of w0s (as rays)
swap_ok = True
for x, o in enumerate(w0):
    a = Pswap * ray(x, o)
    b = ray(x, w0s[x])
    ip = (b.H * a)[0]
    swap_ok &= sp.simplify(ip * sp.conjugate(ip) - (a.H * a)[0] * (b.H * b)[0]) == 0
res = {'swap_maps_w0_to_w0s': bool(swap_ok)}
g0, r0 = analyse(Z1, w0, 'w0')
g1, r1 = analyse(Z1s, w0s, 'w0s')
res['w0'] = r0
res['w0s'] = r1
res['w0_generators_have_G12_G23_zero_and_G11_eq_G33'] = all(sp.simplify(P[0, 1]) == 0 and sp.simplify(P[1, 2]) == 0 and sp.simplify(P[0, 0] - P[2, 2]) == 0 for P in g0)
res['w0s_generators_have_G12_G13_zero_and_G22_eq_G33'] = all(sp.simplify(P[0, 1]) == 0 and sp.simplify(P[0, 2]) == 0 and sp.simplify(P[1, 1] - P[2, 2]) == 0 for P in g1)
res['Z1s_in_dual_cone_of_w0s'] = all(r['compression_psd'] for r in r1)
res['Z1_in_dual_cone_of_w0'] = all(r['compression_psd'] for r in r0)
# exact membership I/3 in K(w0): (1/3) P_e2 + (1/9) sum_{x>=1} P_x
S = sp.Rational(1, 3) * g0[0] + sp.Rational(1, 9) * sum(g0[1:], sp.zeros(3, 3))
res['I3_decomposition_in_K(w0)'] = [[str(sp.simplify(S[i, j])) for j in range(3)] for i in range(3)]
res['I3_decomposition_exact'] = bool(sp.simplify(S - sp.eye(3) / 3) == sp.zeros(3, 3))
json.dump(res, open(os.path.join(HERE, 'exact_minface.json'), 'w'), indent=1)
print(json.dumps({k: v for k, v in res.items() if k not in ('w0', 'w0s')}, indent=1))
