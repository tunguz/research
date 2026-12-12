"""Independent exact model of the 7-basis Fourier configuration (C7 check).

Exact arithmetic in Z[w], w = exp(2 pi i/3): element (a,b) = a + b*w, w^2 = -1 - w.
zeta = exp(i pi/3) = 1 + w.

Alice settings: x=0 standard basis e1,e2,e3; x=1+b (b=0..5) basis diag(1,1,zeta^b) F with
outcome j vector phi = (1, w^j, zeta^b w^{2j}) (unnormalised, norm^2 = 3).
Alice rays a = conj(phi) (the folder's convention; the LP is invariant under global conj anyway).

Bob rank-1 element v kills word w iff <a_{x,w(x)}, v> = 0 for some x.
"""
import itertools
import numpy as np

# ---------------- Z[w] arithmetic -----------------
def add(x, y):
    return (x[0] + y[0], x[1] + y[1])

def neg(x):
    return (-x[0], -x[1])

def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])

def mul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)

def conj(x):
    a, b = x
    return (a - b, -b)

ZERO = (0, 0)
ONE = (1, 0)
W = (0, 1)
W2 = (-1, -1)
ZETA = (1, 1)

def pw(x, n):
    r = ONE
    for _ in range(n):
        r = mul(r, x)
    return r

def iszero(x):
    return x[0] == 0 and x[1] == 0

def tocomplex(x):
    return x[0] + x[1] * complex(-0.5, np.sqrt(3) / 2)

def vconj(v):
    return tuple(conj(c) for c in v)

def herm(a, v):
    """<a, v> = sum conj(a_i) v_i"""
    s = ZERO
    for ai, vi in zip(a, v):
        s = add(s, mul(conj(ai), vi))
    return s

def cross(u, v):
    """bilinear cross product"""
    return (sub(mul(u[1], v[2]), mul(u[2], v[1])),
            sub(mul(u[2], v[0]), mul(u[0], v[2])),
            sub(mul(u[0], v[1]), mul(u[1], v[0])))

def iszerovec(v):
    return all(iszero(c) for c in v)

def parallel(u, v):
    return iszerovec(cross(u, v))

def tonp(v):
    return np.array([tocomplex(c) for c in v], dtype=complex)

# ---------------- configuration -----------------
def alice_phis():
    """list of settings, each a list of 3 exact vectors phi"""
    sets = []
    std = [(ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE)]
    sets.append(std)
    for b in range(6):
        basis = []
        for j in range(3):
            basis.append((ONE, pw(W, j), mul(pw(ZETA, b), pw(W, 2 * j))))
        sets.append(basis)
    return sets

PHIS = alice_phis()
NSET = len(PHIS)
RAYS = []      # exact Alice rays a = conj(phi)
RAYLAB = []    # (x, i)
for x, basis in enumerate(PHIS):
    for i, phi in enumerate(basis):
        RAYS.append(vconj(phi))
        RAYLAB.append((x, i))
NRAY = len(RAYS)

def check_config():
    # bases orthogonal, rays distinct
    for x, basis in enumerate(PHIS):
        for i in range(3):
            for j in range(i + 1, 3):
                assert iszero(herm(basis[i], basis[j])), (x, i, j)
    for p in range(NRAY):
        for q in range(p + 1, NRAY):
            assert not parallel(RAYS[p], RAYS[q])
    return True

def special_lines():
    """all distinct common perpendiculars of pairs of non-parallel Alice rays (exact),
    with S(v) = set of ray indices orthogonal to v."""
    lines = []
    for p in range(NRAY):
        for q in range(p + 1, NRAY):
            v = cross(vconj(RAYS[p]), vconj(RAYS[q]))
            assert not iszerovec(v)
            if any(parallel(v, u) for u in lines):
                continue
            lines.append(v)
    S = []
    for v in lines:
        S.append(frozenset(r for r in range(NRAY) if iszero(herm(RAYS[r], v))))
    return lines, S

# ---------------- words -----------------
NW = 3 ** NSET
WORDS = np.array(list(itertools.product(range(3), repeat=NSET)), dtype=np.int8)  # row-major: setting 0 most significant

def word_index(w):
    idx = 0
    for x in range(NSET):
        idx = idx * 3 + int(w[x])
    return idx

def killed_mask(Sset):
    """boolean mask of words hit by ray set S (i.e. K(S))"""
    m = np.zeros(NW, dtype=bool)
    for r in Sset:
        x, i = RAYLAB[r]
        m |= (WORDS[:, x] == i)
    return m

def excluded_mask(Ssets):
    m = np.ones(NW, dtype=bool)
    for S in Ssets:
        m &= killed_mask(S)
    return m
