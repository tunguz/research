"""Independent computation of the symmetry group of the 18 Alice rays:
all slot permutations sigma such that some unitary (or antiunitary) map sends
every ray a_i to a phase times a_sigma(i).  Test: there are phases c_i with
Gram({c_i a_sigma(i)}) = Gram({a_i}) (unitary) or = conj(Gram({a_i}))
(antiunitary); Gram equality of spanning families implies (anti)unitary
equivalence.  Found by backtracking with phases propagated along nonzero
inner products.  Such maps fix G = I and map lines to lines and planes to
planes, so feasibility at G = I is invariant."""
import numpy as np


def ray_group(geo, tol=1e-9):
    A = [geo._fvec(v) for v in geo.rays]
    n = len(A)
    Gm = np.array([[np.vdot(A[i], A[j]) for j in range(n)] for i in range(n)])
    perms = set()
    # processing order: every slot after the first is non-orthogonal to an
    # earlier one (slot 3 is in another basis than slot 0), so every phase is
    # fixed by an earlier slot (no free phase is set arbitrarily).
    order = [0, 3] + [s for s in range(n) if s not in (0, 3)]
    for target_gram in (Gm, Gm.conj()):
        sigma = [None] * n
        c = [None] * n
        used = [False] * n

        def rec(k):
            if k == n:
                perms.add(tuple(sigma))
                return
            i = order[k]
            for t in range(n):
                if used[t]:
                    continue
                ci = None
                bad = False
                if k == 0:
                    ci = 1.0 + 0j
                else:
                    for j in order[:k]:
                        hv = Gm[sigma[j], t]
                        tv = target_gram[j, i]
                        if abs(abs(hv) - abs(tv)) > tol:
                            bad = True
                            break
                        if abs(hv) > tol and ci is None:
                            ci = tv / (np.conj(c[j]) * hv)
                    if bad:
                        continue
                    assert ci is not None
                ok = True
                for j in order[:k]:
                    if abs(np.conj(c[j]) * ci * Gm[sigma[j], t] - target_gram[j, i]) > 1e-7:
                        ok = False
                        break
                if not ok:
                    continue
                sigma[i], c[i], used[t] = t, ci, True
                rec(k + 1)
                used[t] = False
                sigma[i] = None
        rec(0)
    return sorted(perms)


def word_perms(geo, rperms):
    out = []
    for s in rperms:
        # slot (x,o) -> slot s[3x+o] = (x', o')
        wp = [0] * geo.nw
        for i, w in enumerate(geo.words):
            w2 = [None] * geo.m
            for x, o in enumerate(w):
                x2, o2 = geo.slot[s[3 * x + o]]
                w2[x2] = o2
            wp[i] = geo.widx[tuple(w2)]
        out.append(wp)
    return out


def apply_wperm(mask, wp):
    out = 0
    while mask:
        low = mask & -mask
        w = low.bit_length() - 1
        mask ^= low
        out |= 1 << wp[w]
    return out
