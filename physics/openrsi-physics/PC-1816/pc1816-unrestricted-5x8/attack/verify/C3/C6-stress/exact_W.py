"""Exact proof that W = {I/3} for the 4-MUB configuration (sympy, exact arithmetic).
w0 = (e0, f0, g0, h0) (column 0 of each basis).  Z = [[-1,-1,0],[-1,0,0],[0,0,1]]:
 (1) tr Z = 0 and Z compressed to a^perp is PSD for every ray a of w0  => Z in K_{w0}^*.
 (2) Weyl-Heisenberg D = X^a Zc^b map every basis to itself (rays to rays), so D Z D^dag in K_{D w0}^*.
 (3) sum_D D Z D^dag = 3 tr(Z) I = 0, hence for G in W all nine tr(D Z D^dag G) >= 0 sum to 0, so all
     vanish; (4) the nine conjugates span the 8-dim traceless Hermitian space, so G - I/3 = 0.
 (5) I/3 in W follows from the exact 12-POVM cover (exact_cover.py)."""
import itertools
import sympy as sp

w = sp.Rational(-1, 2) + sp.sqrt(3) * sp.I / 2
Fm = sp.Matrix([[1, 1, 1], [1, w, w**2], [1, w**2, w]])
Bs = [sp.eye(3), Fm, sp.diag(1, 1, w) * Fm, sp.diag(1, 1, w**2) * Fm]
R = [[Bs[x][:, j] for j in range(3)] for x in range(4)]
simp = lambda e: sp.simplify(sp.expand(e))
Z = sp.Matrix([[-1, -1, 0], [-1, 0, 0], [0, 0, 1]])
ok = (Z.trace() == 0)
for x in range(4):
    a = R[x][0]
    u, v = [R[x][j] for j in range(3) if j != 0]       # exact basis of a^perp (other two basis vectors)
    assert simp((a.H * u)[0]) == 0 and simp((a.H * v)[0]) == 0
    m11, m22, m12 = simp((u.H * Z * u)[0]), simp((v.H * Z * v)[0]), simp((u.H * Z * v)[0])
    det = simp(m11 * m22 - m12 * sp.conjugate(m12))
    print('basis', x, 'compression diag', m11, m22, 'det', det)
    ok &= bool(m11 >= 0) and bool(m22 >= 0) and bool(det >= 0)
print('(1) Z in K_w0^*, tr Z = 0:', ok)
X = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
Zc = sp.diag(1, w, w**2)
Ds = [X**a * Zc**b for a in range(3) for b in range(3)]


def same_ray(p, q):
    return simp((p.H * q)[0] * (q.H * p)[0] - (p.H * p)[0] * (q.H * q)[0]) == 0


ok2 = True
for D in Ds:
    for x in range(4):
        for j in range(3):
            img = D * R[x][j]
            ok2 &= any(same_ray(img, R[x][k]) for k in range(3))
print('(2) every WH operator maps each basis to itself:', ok2)
S = sp.zeros(3, 3)
conj = []
for D in Ds:
    C = (D * Z * D.H).applyfunc(simp)
    conj.append(C)
    S += C
print('(3) sum_D D Z D^dag =', S.applyfunc(simp))
# (4) rank of the nine conjugates as real 9-vectors (Hermitian coordinates)
vecs = []
for C in conj:
    row = []
    for i in range(3):
        row.append(sp.re(C[i, i]))
    for i, j in itertools.combinations(range(3), 2):
        row += [sp.re(C[i, j]), sp.im(C[i, j])]
    vecs.append([simp(t) for t in row])
M = sp.Matrix(vecs)
print('(4) exact rank of span{D Z D^dag} =', M.rank(simplify=True), '(traceless Hermitian space has dim 8)')
