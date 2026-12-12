#!/usr/bin/env python3
"""Informational extras for C1-a (exact, uses my indep_library_check.py only).
(i)  distinct minimum covers among the 144 unblocked 6-subsets; how many contain
     one of the three unblocked 5-subsets;
(ii) are the three 5x9 covers images of one another under a symmetry of Phi_3
     that preserves the library: Alice -> U, Bob -> conj(U), U = permutation x
     diag(1, zeta^a, zeta^b)?  (U x conj U) Phi_3 = Phi_3, so such images are
     equivalent strategies.
Usage: python -B extras.py indep_library_check_results.json OUT.json
"""
import itertools
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import indep_library_check as M   # noqa: E402


def main(res_path, out_path):
    res = json.load(open(res_path))
    vecs, R, sizes, HZ, BZ, B = M.build()
    rec6 = [r for r in res['shapes'] if r['shape'] == [6, 7]][0]
    rec5 = [r for r in res['shapes'] if r['shape'] == [5, 8]][0]
    five = [set(S) for S in rec5['unblocked_subsets']]
    covers = {}
    contain = 0
    for S in rec6['unblocked_subsets']:
        ex = M_ex(S, R, BZ, B)
        found = []
        for c in itertools.combinations(range(22), 9):
            m = sum(1 << y for y in c)
            if all(m & e for e in ex):
                found.append(c)
        assert len(found) == 1
        covers[found[0]] = covers.get(found[0], 0) + 1
        contain += any(f <= set(S) for f in five)
    out = {'distinct_min_covers_of_144': {str(list(k)): v for k, v in covers.items()},
           'n_unblocked6_containing_an_unblocked5': contain}

    # (ii) symmetry images
    def apply(U, v):  # U = (perm, phases): (Uv)_i = phase_i * v_perm[i]
        perm, ph = U
        return tuple(M.mul(ph[i], v[perm[i]]) for i in range(3))

    def conjU(U):
        perm, ph = U
        return (perm, tuple(M.cj(p) for p in ph))

    def ray_index(v):
        js = [j for j, w in enumerate(R) if M.proportional(v, w)]
        assert len(js) == 1
        return js[0]
    bidx = {tuple(sorted(t)): k for k, t in enumerate(B)}

    def basis_image(U, k):
        return bidx[tuple(sorted(ray_index(apply(U, R[i])) for i in B[k]))]
    images = {}
    S = [sorted(s) for s in five]
    bob = list(range(1, 10))
    for perm in itertools.permutations(range(3)):
        for a in range(6):
            for b in range(6):
                U = (perm, (M.ONE, M.POW[a], M.POW[b]))
                A_img = sorted(basis_image(U, k) for k in S[0])
                B_img = sorted(basis_image(conjU(U), k) for k in bob)
                if B_img == bob:
                    for j, Sj in enumerate(S):
                        if A_img == Sj:
                            images.setdefault(j, []).append([list(perm), a, b])
    out['images_of_first_5x9_cover_under_U_x_conjU_preserving_bob_1to9'] = {
        str(S[j]): v[:3] for j, v in images.items()}
    json.dump(out, open(out_path, 'w'), indent=1)
    print(json.dumps(out))


def M_ex(S, R, BZ, B):
    settings = [B[x] for x in S]
    out = []
    for word in itertools.product(*settings):
        s = 0
        for y, t in enumerate(B):
            if all(any(BZ[r][t[b]] for r in word) for b in range(3)):
                s |= 1 << y
        out.append(s)
    return out


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
