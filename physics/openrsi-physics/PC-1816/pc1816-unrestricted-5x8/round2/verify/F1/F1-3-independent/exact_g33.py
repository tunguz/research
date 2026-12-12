#!/usr/bin/env python3
"""Exact (sympy, Q(sqrt3, i)) certificates for the G33 statements of claim F1-3.
Standalone: rebuilds the rays exactly; uses no floating point for the decisions.

Model facts used: G in W  =>  G in K(w) = sum_{a in w} PSD(a^perp) for EVERY word w.
Dual: Z in K(w)^*  <=>  the compression of Z to a^perp is PSD for every ray a of w.
Then <Z, G> >= 0 for all G in K(w).

(1) Z1 = [[-1,-1,0],[-1,0,0],[0,0,1]] in K(w0)^*, w0 = (e1; outcome 0 of every Fourier
    basis).  Group average of Z1 = diag(-1/2,-1/2,1) -> (3 G33 - 1)/2 >= 0 on W.
    Equality G33 = 1/3 forces <h Z1, G> = 0 for all 72 h; complementary slackness on
    w0 and swap(w0) then forces G = I/3 (kernel vectors computed exactly below).
(2) Z2 = [[0,0,-3-sqrt3 i],[0,4,0],[-3+sqrt3 i,0,-3]] in K(w1)^*, w1 = (2,0,0,1,1,2,2).
    <Z2, diag(.3,.3,.4)> = 0, group average diag(2,2,-3) -> 2 - 5 G33 >= 0 on W.
    Equality G33 = 2/5 forces <h Z2, G - diag(.3,.3,.4)> = 0 for all h; the span of
    {h Z2} + {I} is exactly {M : M12 = 0}, so the face lies in the G12-plane.
"""
import itertools, json, os
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
s3 = sp.sqrt(3)
I = sp.I
w = sp.Rational(-1, 2) + s3 / 2 * I          # omega
z = sp.Rational(1, 2) + s3 / 2 * I           # zeta = e^{i pi/3}


def simp(x):
    return sp.nsimplify(sp.expand(x)) if False else sp.simplify(sp.expand(x))


def conjv(v):
    return [sp.conjugate(x) for x in v]


# exact steered rays (unnormalised, a = conj(u)*sqrt3 for Fourier); index (x, o)
RAYS = {}
for o in range(3):
    e = [0, 0, 0]; e[o] = 1
    RAYS[(0, o)] = [sp.Integer(c) for c in e]
for b in range(6):
    for k in range(3):
        u = [sp.Integer(1), sp.expand(w ** k), sp.expand(z ** b * w ** (2 * k))]
        RAYS[(1 + b, k)] = [sp.expand(c) for c in conjv(u)]


def perp_basis(a):
    a1, a2, a3 = a
    if sp.simplify(a1) != 0:
        return [[sp.conjugate(a2), -sp.conjugate(a1), 0], [sp.conjugate(a3), 0, -sp.conjugate(a1)]]
    if sp.simplify(a2) != 0:
        return [[1, 0, 0], [0, sp.conjugate(a3), -sp.conjugate(a2)]]
    return [[1, 0, 0], [0, 1, 0]]


def compress(Z, a):
    V = perp_basis(a)
    for v in V:  # exact orthogonality check
        assert sp.simplify(sum(sp.conjugate(a[i]) * v[i] for i in range(3))) == 0
    C = [[sp.simplify(sp.expand(sum(sp.conjugate(V[p][i]) * Z[i][j] * V[q][j] for i in range(3) for j in range(3))))
          for q in range(2)] for p in range(2)]
    return C


def psd2(C):
    d1, d2 = sp.simplify(C[0][0]), sp.simplify(C[1][1])
    det = sp.simplify(sp.expand(C[0][0] * C[1][1] - C[0][1] * C[1][0]))
    ok = bool(sp.im(d1) == 0 and sp.im(d2) == 0 and sp.im(det) == 0 and d1 >= 0 and d2 >= 0 and det >= 0)
    return ok, str(d1), str(d2), str(det)


def check_cert(Z, word):
    out = []
    allok = True
    for x, o in enumerate(word):
        a = RAYS[(x, o)]
        C = compress(Z, a)
        ok, d1, d2, det = psd2(C)
        allok &= ok
        out.append({'ray': [str(c) for c in a], 'psd': ok, 'C11': d1, 'C22': d2, 'det': det})
    return allok, out


res = {}
Z1 = [[-1, -1, 0], [-1, 0, 0], [0, 0, 1]]
Z1 = [[sp.Integer(c) for c in r] for r in Z1]
w0 = (0, 0, 0, 0, 0, 0, 0)
ok1, det1 = check_cert(Z1, w0)
res['Z1_word'] = w0
res['Z1_in_dual_cone'] = ok1
res['Z1_compressions'] = det1
res['Z1_trace'] = str(sum(Z1[i][i] for i in range(3)))

Z2 = [[0, 0, -3 - s3 * I], [0, 4, 0], [-3 + s3 * I, 0, -3]]
Z2 = [[sp.sympify(c) for c in r] for r in Z2]
w1 = (2, 0, 0, 1, 1, 2, 2)
ok2, det2 = check_cert(Z2, w1)
res['Z2_word'] = w1
res['Z2_in_dual_cone'] = ok2
res['Z2_compressions'] = det2
d334 = [[sp.Rational(3, 10), 0, 0], [0, sp.Rational(3, 10), 0], [0, 0, sp.Rational(2, 5)]]
res['<Z2,d334>'] = str(sp.simplify(sum(Z2[i][j] * d334[j][i] for i in range(3) for j in range(3))))
res['<Z1,I/3>'] = str(sp.simplify(sum(Z1[i][i] for i in range(3)) / 3))

# ---- exact symmetry group (monomial, 6th-root phases, optional conjugation)
roots = [sp.expand(z ** k) for k in range(6)]


def apply(U, cj, v):
    vv = conjv(v) if cj else v
    return [sp.expand(sum(U[i][j] * vv[j] for j in range(3))) for i in range(3)]


def same_ray(u, v):
    # u ~ v iff u x conj... check |<u,v>|^2 == |u|^2 |v|^2
    ip = sum(sp.conjugate(u[i]) * v[i] for i in range(3))
    nu = sum(sp.conjugate(c) * c for c in u); nv = sum(sp.conjugate(c) * c for c in v)
    return sp.simplify(sp.expand(ip * sp.conjugate(ip) - nu * nv)) == 0


keys = list(RAYS.keys())
group = []
for P in itertools.permutations(range(3)):
    for p2 in range(6):
        for p3 in range(6):
            ph = [1, roots[p2], roots[p3]]
            U = [[ph[j] if P[i] == j else 0 for j in range(3)] for i in range(3)]
            for cj in (False, True):
                img = {}
                okg = True
                for kk in keys:
                    im = apply(U, cj, RAYS[kk])
                    t = [k2 for k2 in keys if same_ray(im, RAYS[k2])]
                    if len(t) != 1:
                        okg = False; break
                    img[kk] = t[0]
                if not okg:
                    continue
                bm = {}
                for kk, t in img.items():
                    if bm.setdefault(kk[0], t[0]) != t[0]:
                        okg = False; break
                if okg and len(set(bm.values())) == 7:
                    group.append((U, cj, img))
res['exact_group_order'] = len(group)
print('group order', len(group), flush=True)


def actM(U, cj, M):
    Mc = [[sp.conjugate(c) for c in r] for r in M] if cj else M
    Ud = [[sp.conjugate(U[j][i]) for j in range(3)] for i in range(3)]
    A = [[sum(U[i][k] * Mc[k][l] for k in range(3)) for l in range(3)] for i in range(3)]
    return [[sp.expand(sum(A[i][l] * Ud[l][j] for l in range(3))) for j in range(3)] for i in range(3)]


def hv(M):
    v = [M[0][0], M[1][1], M[2][2]]
    for (i, j) in [(0, 1), (0, 2), (1, 2)]:
        v += [sp.re(M[i][j]), sp.im(M[i][j])]
    return [sp.simplify(c) for c in v]


for nm, Z in (('Z1', Z1), ('Z2', Z2)):
    imgs = [actM(U, cj, Z) for U, cj, _ in group]
    avg = [[sp.simplify(sum(M[i][j] for M in imgs) / len(imgs)) for j in range(3)] for i in range(3)]
    res[nm + '_group_average'] = [[str(c) for c in r] for r in avg]
    Mspan = sp.Matrix([hv(M) for M in imgs] + [hv([[1, 0, 0], [0, 1, 0], [0, 0, 1]])])
    rk = Mspan.rank(simplify=True)
    ns = Mspan.nullspace(simplify=True)
    res[nm + '_span_rank_with_I'] = int(rk)
    # coordinates order: G11,G22,G33,Re12,Im12,Re13,Im13,Re23,Im23
    res[nm + '_orthogonal_complement_basis'] = [[str(sp.simplify(c)) for c in v] for v in ns]
    print(nm, 'avg', res[nm + '_group_average'], 'rank', rk, 'complement', res[nm + '_orthogonal_complement_basis'], flush=True)
    # images of the word under the group are words; record the image of w under swap
# kernels for complementary slackness on w0
kers = []
for x, o in enumerate(w0):
    a = RAYS[(x, o)]
    V = perp_basis(a)
    C = sp.Matrix(compress(Z1, a))
    nsC = C.nullspace(simplify=True)
    kv = [sp.simplify(sum(nsC[0][p] * V[p][i] for p in range(2))) for i in range(3)] if nsC else None
    kers.append({'ray': [str(c) for c in a], 'kernel_dim': len(nsC), 'kernel_vector_in_C3': [str(c) for c in kv] if kv else None})
res['w0_compression_kernels'] = kers
# exact primal decomposition of I/3 in K(w0): (1/3) e2 e2^* + (1/18) sum_x u_x u_x^*
acc = sp.zeros(3, 3)
acc[1, 1] = sp.Rational(1, 3)
for kd in kers[1:]:
    u = sp.Matrix([sp.sympify(c) for c in kd['kernel_vector_in_C3']])
    nrm = sp.simplify((u.H * u)[0])
    acc += sp.Rational(1, 6) * (u * u.H) / nrm * sp.Rational(2, 3) * sp.Rational(3, 2) * sp.Rational(1, 3) * 3 / 3
res['I3_decomposition_check_sum'] = [[str(sp.simplify(acc[i, j])) for j in range(3)] for i in range(3)]
json.dump(res, open(os.path.join(HERE, 'exact_g33.json'), 'w'), indent=1)
print(json.dumps({k: v for k, v in res.items() if 'compressions' not in k}, indent=1))
