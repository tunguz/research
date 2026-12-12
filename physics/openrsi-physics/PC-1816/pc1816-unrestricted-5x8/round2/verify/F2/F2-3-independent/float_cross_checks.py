#!/usr/bin/env python3
"""Floating-point cross-checks for the independent exact checker (claim F2-3).

1. The configuration built from the stated definition equals (as a set of bases
   of lines) the round-one reference entry 'mubF6_s6:000|001|002|003|004|005'
   of attack/povm/families/data/cfg_queue1.json (read as input data only).
2. For every separator of each certificate: the exact positivity masks of
   indep_ball_check.py agree with float evaluations (line values v^+ K v and the
   eigenvalues of the 2x2 compression of K to a^perp computed with numpy from an
   orthonormal basis obtained by SVD), except where the float value is within
   tolerance of zero (exact ties are decided by the exact code).
3. The ball margin is re-derived numerically: max over the ball of 3 Tr(K G)
   computed as Tr K + r ||K0||_F and checked negative; plus random sampling of
   trace-one Hermitian G on the sphere ||3G - I||_F = r.
"""
import json
import sys
import itertools
import numpy as np

sys.path.insert(0, '.')
import indep_ball_check as ic

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
CERT = ROOT + '/round2/fourier/uniform/cert/'


def fl(x):
    return float(x[0]) + 1j * float(x[1]) * np.sqrt(3.0)


def main():
    out = {}
    bases = ic.build_configuration()
    rays = np.array([[fl(x) for x in a] for B in bases for a in B])
    rays = rays / np.linalg.norm(rays, axis=1, keepdims=True)
    # ---- 1. compare with round-one reference
    ref = [e for e in json.load(open(ROOT + '/attack/povm/families/data/cfg_queue1.json'))
           if e['name'] == 'mubF6_s6:000|001|002|003|004|005'][0]
    refb = [np.array([[c[0] + 1j * c[1] for c in u] for u in B]) for B in ref['alice']]

    def same_line(u, v):
        return abs(abs(np.vdot(u, v)) - np.linalg.norm(u) * np.linalg.norm(v)) < 1e-9

    def match(bases_a, bases_b):
        used = set()
        for A in bases_a:
            ok = False
            for j, B in enumerate(bases_b):
                if j in used:
                    continue
                if all(any(same_line(a, b) for b in B) for a in A):
                    used.add(j)
                    ok = True
                    break
            if not ok:
                return False
        return len(used) == len(bases_b)
    mine_u = [rays[3 * x:3 * x + 3].conj() for x in range(7)]        # outcome vectors u = conj(a)
    mine_a = [rays[3 * x:3 * x + 3] for x in range(7)]
    out['reference_matches_outcome_vectors'] = bool(match(mine_u, refb))
    out['reference_matches_steered_rays'] = bool(match(mine_a, refb))
    # orthonormality of reference
    out['reference_orthonormal'] = bool(all(np.allclose(B @ B.conj().T, np.eye(3), atol=1e-9) for B in refb))

    # ---- lines (float) from my exact construction, for the mask comparison
    lines = {}
    allrays = [a for B in bases for a in B]
    for i, j in itertools.combinations(range(21), 2):
        v = ic.null_vector([[ic.fconj(x) for x in allrays[i]], [ic.fconj(x) for x in allrays[j]]])
        lines.setdefault(ic.canon(v), v)
    L = np.array([[fl(x) for x in v] for v in lines.values()])
    L = L / np.linalg.norm(L, axis=1, keepdims=True)
    out['float_line_count'] = len(L)
    # plane bases by SVD
    planes = []
    for a in rays:
        _, _, vh = np.linalg.svd(a.conj().reshape(1, 3))
        Q = vh[1:].conj().T        # columns span a^perp
        assert np.allclose(a.conj() @ Q, 0, atol=1e-12)
        planes.append(Q)
    rng = np.random.default_rng(12345)
    line_ints = [ic.outer_int(ic.to_int_vec(v)) for v in lines.values()]
    for name in ['ball_r006.json', 'ball_r008.json', 'ball_r010.json']:
        cert = json.load(open(CERT + name))
        exact = json.load(open('check_%s.json' % name[5:9]))
        rn2, rd2 = cert['radius_squared']
        r = np.sqrt(rn2 / rd2)
        Ks = []
        for M in cert['separators']:
            K = np.array([[M[i][j][0] + M[i][j][1] * np.exp(2j * np.pi / 3) for j in range(3)] for i in range(3)])
            assert np.allclose(K, K.conj().T)
            Ks.append(K)
        # recompute exact masks with the exact module (same code path as the main check) to compare
        nl = len(L)
        disagreements = 0
        near_zero = 0
        worst_margin = -np.inf
        sample_max = -np.inf
        for K, M in zip(Ks, cert['separators']):
            # float line values
            vals = np.real(np.einsum('li,ij,lj->l', L.conj(), K, L))
            pl = []
            for Q in planes:
                C = Q.conj().T @ K @ Q
                pl.append(np.linalg.eigvalsh((C + C.conj().T) / 2).min())
            pl = np.array(pl)
            # exact mask via exact module on this K
            Kpq = [[ic.track_pair_to_pq(M[i][j]) for j in range(3)] for i in range(3)]
            # float decisions with tolerance
            scale = np.abs(K).max()
            tol = 1e-9 * scale
            fmask_l = vals >= -tol
            fmask_p = pl >= -tol
            near_zero += int(np.sum(np.abs(vals) < tol) + np.sum(np.abs(pl) < tol))
            # exact (recomputed here with the exact module's routines)
            ex_l = []
            for V in line_ints:
                re, im = ic.tr_KV2(Kpq, V)
                ex_l.append(re >= 0)
            ex_p = []
            A4 = ic.adj4(Kpq)
            trK2 = sum(Kpq[i][i][0] for i in range(3))
            for B in bases:
                for a in B:
                    ai = ic.to_int_vec(a)
                    V = ic.outer_int(ai)
                    n2 = sum(x * x + 3 * y * y for x, y in ai)
                    re, _ = ic.tr_KV2(Kpq, V)
                    d4, _ = ic.tr_AV(A4, V)
                    ex_p.append((n2 * trK2 - re) >= 0 and d4 >= 0)
            for fl_, ex_, v_ in zip(np.concatenate([fmask_l, fmask_p]), ex_l + ex_p, np.concatenate([vals, pl])):
                if bool(fl_) != bool(ex_) and abs(v_) >= tol:
                    disagreements += 1
            # ball margin numerically
            t = np.trace(K).real
            K0 = K - t / 3 * np.eye(3)
            worst_margin = max(worst_margin, t + r * np.linalg.norm(K0))
            # random points on the sphere ||3G - I|| = r
            for _ in range(20):
                X = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
                X = (X + X.conj().T) / 2
                X -= np.trace(X).real / 3 * np.eye(3)
                X *= r / np.linalg.norm(X)
                G = (np.eye(3) + X) / 3
                sample_max = max(sample_max, np.trace(K @ G).real)
        out[name] = {'mask_disagreements_beyond_tolerance': disagreements,
                     'near_zero_values': near_zero,
                     'max_over_separators_of_TrK_plus_r_normK0 (must be < 0)': float(worst_margin),
                     'max_sampled_Tr_KG_on_sphere (must be < 0)': float(sample_max),
                     'exact_cap': exact['cap_exact']}
    json.dump(out, open('float_cross_checks.json', 'w'), indent=1)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
