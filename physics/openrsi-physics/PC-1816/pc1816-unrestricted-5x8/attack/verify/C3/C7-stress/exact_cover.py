#!/usr/bin/env python3
"""EXACT check (integer arithmetic in Z[omega]) of the claimed 7-setting Bob
cover for the 7-basis Fourier configuration
    std basis + diag(1,1,zeta^b) F,  b = 0..5,  zeta = exp(i pi/3),
at the maximally entangled state (G = I).

Independent construction (does not use the track's code).  Elements of
Z[omega] are pairs (a, b) = a + b*omega, omega^2 = -1 - omega; zeta = 1 + omega.
Bob settings checked:
  * trine POVM  {(2/3) v_k v_k^dag (k=0,1,2), e3 e3^dag},  v_k = (1,-omega^k,0)/sqrt2
  * six projective bases {e1, (0,1,c)/sqrt2, (0,1,-c)/sqrt2}, c = -zeta^t, t=0,1,2
                     and {e2, (1,0,c)/sqrt2, (1,0,-c)/sqrt2}, c = -zeta^t, t=0,1,2
A word (w_0; j_0..j_5) is excluded by a setting iff every POVM element is
orthogonal to at least one ray of the word (then no Bob answer is compatible).
Also verifies exactly that every setting sums to the identity.
"""
import itertools
import json
import os
from fractions import Fraction as Fr


def add(x, y): return (x[0] + y[0], x[1] + y[1])
def neg(x): return (-x[0], -x[1])
def mul(x, y):
    a, b = x; c, d = y
    # (a+bw)(c+dw) = ac + (ad+bc) w + bd w^2 = (ac - bd) + (ad + bc - bd) w
    return (a * c - b * d, a * d + b * c - b * d)
def conj(x):
    a, b = x  # conj(a + b w) = a + b w^2 = (a - b) - b w
    return (a - b, -b)
def zpow(z, n):
    r = (1, 0)
    for _ in range(n % 6 if z == ZETA else n % 3):
        r = mul(r, z)
    return r


ONE, ZERO, OMEGA, ZETA = (1, 0), (0, 0), (0, 1), (1, 1)
assert mul(ZETA, ZETA) == OMEGA            # zeta^2 = omega
assert zpow(ZETA, 3) == (-1, 0)            # zeta^3 = -1


def ip(u, v):
    s = ZERO
    for a, b in zip(u, v):
        s = add(s, mul(conj(a), b))
    return s


def build_alice():
    al = [[(ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE)]]
    for b in range(6):
        B = []
        for j in range(3):
            w = (1, 0)
            for _ in range(j):
                w = mul(w, OMEGA)
            w2 = mul(w, w)
            B.append((ONE, w, mul(zpow(ZETA, b), w2)))
        al.append(B)
    # exact orthogonality inside each basis
    for B in al:
        for u, v in itertools.combinations(B, 2):
            assert ip(u, v) == ZERO
    return al


def outer_sum(vecs_weights):
    """sum_k w_k u_k u_k^dag with Fraction weights; entries as (Fr, Fr) in Q(omega)."""
    M = [[(Fr(0), Fr(0)) for _ in range(3)] for _ in range(3)]
    for u, wt in vecs_weights:
        for i in range(3):
            for j in range(3):
                e = mul(u[i], conj(u[j]))
                M[i][j] = (M[i][j][0] + wt * e[0], M[i][j][1] + wt * e[1])
    return M


def is_identity(M):
    return all(M[i][j] == ((Fr(1) if i == j else Fr(0)), Fr(0)) for i in range(3) for j in range(3))


def settings():
    S = []
    # trine: v_k = (1, -omega^k, 0), weight (2/3)*(1/2) = 1/3 on the unnormalised vector
    tri = []
    wk = ONE
    for k in range(3):
        tri.append(((ONE, neg(wk), ZERO), Fr(1, 3)))
        wk = mul(wk, OMEGA)
    tri.append(((ZERO, ZERO, ONE), Fr(1)))
    S.append(('trine+e3', tri))
    for t in range(3):
        c = neg(zpow(ZETA, t))
        S.append(('e1-basis t=%d' % t, [((ONE, ZERO, ZERO), Fr(1)), ((ZERO, ONE, c), Fr(1, 2)), ((ZERO, ONE, neg(c)), Fr(1, 2))]))
    for t in range(3):
        c = neg(zpow(ZETA, t))
        S.append(('e2-basis t=%d' % t, [((ZERO, ONE, ZERO), Fr(1)), ((ONE, ZERO, c), Fr(1, 2)), ((ONE, ZERO, neg(c)), Fr(1, 2))]))
    return S


def main():
    al = build_alice()
    m = len(al)
    words = list(itertools.product(range(3), repeat=m))
    S = settings()
    out = {'settings': [], 'n_words': len(words)}
    excl_sets = []
    for name, els in S:
        assert is_identity(outer_sum(els)), name
        # rays orthogonal to each element
        Z = []
        for u, _ in els:
            Z.append({(x, o) for x in range(m) for o in range(3) if ip(u, al[x][o]) == ZERO})
        ex = set()
        for wi, w in enumerate(words):
            if all(any((x, w[x]) in Ze for x in range(m)) for Ze in Z):
                ex.add(wi)
        excl_sets.append(ex)
        out['settings'].append({'name': name, 'sums_to_identity_exact': True, 'n_excluded': len(ex),
                                'orth_rays_per_element': [sorted(z) for z in Z]})
        print(name, 'excludes', len(ex))
    union = set().union(*excl_sets)
    out['covered'] = len(union)
    out['all_covered'] = len(union) == len(words)
    # minimality inside these 7: is any single setting redundant?
    out['redundant_settings'] = [S[i][0] for i in range(len(S))
                                 if len(set().union(*[excl_sets[j] for j in range(len(S)) if j != i])) == len(words)]
    # uniquely-covered words per setting
    cnt = {}
    for ex in excl_sets:
        for w in ex:
            cnt[w] = cnt.get(w, 0) + 1
    out['multiplicity_hist'] = {}
    for w in range(len(words)):
        k = cnt.get(w, 0)
        out['multiplicity_hist'][k] = out['multiplicity_hist'].get(k, 0) + 1
    print('covered', len(union), 'of', len(words), 'redundant:', out['redundant_settings'], 'mult hist', out['multiplicity_hist'])
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'exact_cover_result.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
