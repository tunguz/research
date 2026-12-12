"""Shared helpers for round-two track Z (Z6c phase-copy family).

Configurations are lists of Alice bases given by STEERED rays (convention of
search/evaluator.py).  The Z6c configurations are
    std basis  +  { diag(1, z^(k a), z^(k b)) O : k = 0..5 },  z = exp(i pi/3),
for an Eisenstein seed O (columns in Z[omega]^3 up to a scalar) and a
generator (a, b) of a cyclic subgroup of Z6 x Z6 (attack/povm/families/
make_configs.py).  Nothing here writes outside round2/phasecopy.
"""
import itertools
import json
import os
import sys
import warnings

import numpy as np

warnings.filterwarnings('ignore')

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'  # patched for replay
FAM = os.path.join(ROOT, 'attack', 'povm', 'families')
SEARCH = os.path.join(ROOT, 'search')
for p in (SEARCH, FAM):
    if p not in sys.path:
        sys.path.insert(0, p)

ZETA = np.exp(1j * np.pi / 3)
OMEGA = np.exp(2j * np.pi / 3)
PERMS = [list(p) for p in itertools.permutations(range(3))]


def to_alice(spec):
    return [[np.array([complex(*z) for z in v]) for v in B] for B in spec]


def enc(al):
    return [[[[float(z.real), float(z.imag)] for z in v] for v in B] for B in al]


def nrm(v):
    v = np.asarray(v, dtype=complex)
    return v / np.linalg.norm(v)


def same_ray(a, b, tol=1e-8):
    return abs(abs(np.vdot(a, b)) - 1) < tol


def distinct_bases(al, tol=1e-8):
    out = []
    for B in al:
        B = [nrm(v) for v in B]
        dup = False
        for C in out:
            if all(any(same_ray(u, v, tol) for v in C) for u in B):
                dup = True
                break
        if not dup:
            out.append(B)
    return out


def load_seeds():
    return json.load(open(os.path.join(FAM, 'data', 'seeds_eis21.json')))


def seed_matrix(s):
    return np.array([[complex(*z) for z in row] for row in s['matrix']])


def subgroup(a, b, n=6):
    return sorted({((k * a) % n, (k * b) % n) for k in range(n)})


def z6c_config(O, a, b):
    """std + diag(1, z^e1, z^e2) O for (e1, e2) in <(a, b)> (float)."""
    al = [[np.eye(3, dtype=complex)[k] for k in range(3)]]
    for e1, e2 in subgroup(a, b):
        M = np.diag([1, ZETA ** e1, ZETA ** e2]) @ O
        al.append([nrm(M[:, j]) for j in range(3)])
    return al


# ------------------------------------------------------------ equivalences
def all_rays(al):
    return [v for B in al for v in B]


def mod_pattern(v):
    return tuple(np.round(np.abs(v) ** 2, 6).tolist())


def invariant(al):
    """Cheap invariant under unitaries and complex conjugation:
    number of bases, sorted list of rounded |<a,b>|^2 over ray pairs."""
    R = all_rays(al)
    g = sorted(round(abs(np.vdot(a, b)) ** 2, 6) for a, b in itertools.combinations(R, 2))
    return (len(al), tuple(g))


def mono_invariant(al):
    """Invariant under monomial unitaries and conjugation: adds the multiset of
    sorted squared-modulus vectors of the rays."""
    pats = sorted(tuple(sorted(mod_pattern(v))) for v in all_rays(al))
    return invariant(al) + (tuple(pats),)


def bases_match(A, B, tol=1e-7):
    """Do the sets of bases A and B coincide (rays up to phase)?"""
    if len(A) != len(B):
        return False
    used = [False] * len(B)
    for X in A:
        hit = False
        for j, Y in enumerate(B):
            if used[j]:
                continue
            if all(any(same_ray(u, v, tol) for v in Y) for u in X):
                used[j] = True
                hit = True
                break
        if not hit:
            return False
    return True


def find_monomial(A, B, tol=1e-7):
    """Find (perm, conj, d) with diag(e^{i d}) P conj^c(A) = B as sets of bases.
    Returns a dict or None.  Exhaustive over P, c; D is forced by anchors."""
    if len(A) != len(B):
        return None
    RB = all_rays(B)
    for c in (False, True):
        for P in PERMS:
            Pm = np.eye(3)[P]
            A2 = [[Pm @ (np.conj(v) if c else v) for v in X] for X in A]
            RA = all_rays(A2)
            # anchors: pick rays to determine d1-d0, d2-d0
            sup = [tuple(i for i in range(3) if abs(v[i]) > 1e-9) for v in RA]
            full = [i for i, s in enumerate(sup) if len(s) == 3]
            anchors = []
            if full:
                anchors = [full[0]]
            else:
                # need supports connecting coordinates
                got = set()
                for i, s in enumerate(sup):
                    if len(s) == 2 and not set([frozenset(s)]) <= got:
                        anchors.append(i)
                        got.add(frozenset(s))
                        if len(got) >= 2:
                            break
            def cands(v):
                pv = mod_pattern(v)
                return [w for w in RB if mod_pattern(w) == pv]
            def d_from(v, w, d):
                # w ~ diag(e^{i d}) v : phase of w_j/v_j minus phase of w_i/v_i
                s = [i for i in range(3) if abs(v[i]) > 1e-9]
                i0 = s[0]
                for j in s[1:]:
                    val = np.angle((w[j] / v[j]) / (w[i0] / v[i0]))
                    key = (i0, j)
                    if key in d:
                        if abs(np.exp(1j * (d[key] - val)) - 1) > 1e-6:
                            return None
                    else:
                        d[key] = val
                return d
            def solve_d(d):
                # d contains differences (i0, j) -> phi_j - phi_i0
                phi = [None, None, None]
                pairs = dict(d)
                while any(p is None for p in phi):
                    # seed one unknown coordinate per connected component
                    phi[[k for k in range(3) if phi[k] is None][0]] = 0.0
                    changed = True
                    while changed:
                        changed = False
                        for (i, j), val in pairs.items():
                            if phi[i] is not None and phi[j] is None:
                                phi[j] = phi[i] + val; changed = True
                            elif phi[j] is not None and phi[i] is None:
                                phi[i] = phi[j] - val; changed = True
                for (i, j), val in pairs.items():
                    if abs(np.exp(1j * (phi[j] - phi[i] - val)) - 1) > 1e-6:
                        return None
                return phi
            def rec(k, d):
                if k == len(anchors):
                    phi = solve_d(d)
                    if phi is None:
                        return None
                    D = np.diag(np.exp(1j * np.array(phi)))
                    A3 = [[D @ v for v in X] for X in A2]
                    if bases_match(A3, B, tol):
                        return phi
                    return None
                v = RA[anchors[k]]
                for w in cands(v):
                    d2 = d_from(v, w, dict(d))
                    if d2 is None:
                        continue
                    r = rec(k + 1, d2)
                    if r is not None:
                        return r
                return None
            phi = rec(0, {})
            if phi is not None:
                return {'perm': P, 'conj': c, 'phases': [float(x) for x in phi]}
    return None


def unitary_to_std(beta):
    """Unitary V with V beta_i = e_i (rows = beta_i^dagger)."""
    return np.array([np.conj(nrm(v)) for v in beta])


def find_unitary(A, B, tol=1e-7):
    """A must contain the standard basis.  Finds a unitary/antiunitary map
    A -> B: returns (index of the basis of B that is the image of std, monomial
    data) or None."""
    if len(A) != len(B):
        return None
    for i, beta in enumerate(B):
        V = unitary_to_std(beta)
        B2 = [[V @ v for v in Y] for Y in B]
        r = find_monomial(A, B2, tol)
        if r is not None:
            return {'std_image_basis': i, **r}
    return None
