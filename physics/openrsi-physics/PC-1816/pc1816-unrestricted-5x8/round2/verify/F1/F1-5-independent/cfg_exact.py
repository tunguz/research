#!/usr/bin/env python3
"""Independent exact rebuild (F1-5 verification) of the seven-basis Fourier
configuration: standard basis + diag(1,1,zeta^b) F, b = 0..5 (zeta = e^{i pi/3}).

All combinatorics are done EXACTLY in the Eisenstein integers Z[w], w = e^{2 pi i/3}
(an element a + b w is stored as the integer pair (a, b)).  Fourier rays are scaled
by sqrt(3) so that every entry is a sixth root of unity.

Generators (model of search/povm_check.Cone, rebuilt from its definition, not from
its code):
  * lines  = all common perpendiculars conj(a x b) of two non-parallel Alice rays
             (deduplicated up to scalars), mask = words containing a ray orthogonal
             to the line;
  * planes = one per distinct Alice ray a (PSD(a-perp)), mask = words containing a.
Words: itertools.product order over the 7 settings (setting 0 = standard basis),
the same ordering convention as search/evaluator.Config.

Symmetry group: all maps v -> U v or v -> U conj(v) with U = P diag(1, z2, z3),
P any 3x3 permutation, z in sixth roots of unity, that permute the Alice rays and
preserve the partition into settings.  Exact.

Saves cfg_exact.npz with masks (bool), generator vectors, group permutations.
"""
import itertools
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------------------------------------------------------- Z[w] arithmetic
def emul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def eadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def esub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def econj(x):
    a, b = x
    return (a - b, -b)


ZERO = (0, 0)
ONE = (1, 0)
W = (0, 1)
W2 = (-1, -1)


def wpow(k):
    return [ONE, W, W2][k % 3]


def zpow(k):
    # zeta = e^{i pi/3} = 1 + w
    out = ONE
    for _ in range(k % 6):
        out = emul(out, (1, 1))
    return out


def to_complex(x):
    w = np.exp(2j * np.pi / 3)
    return x[0] + x[1] * w


def vec_complex(v):
    return np.array([to_complex(z) for z in v])


def cross_conj(a, b):
    c = (esub(emul(a[1], b[2]), emul(a[2], b[1])),
         esub(emul(a[2], b[0]), emul(a[0], b[2])),
         esub(emul(a[0], b[1]), emul(a[1], b[0])))
    return tuple(econj(z) for z in c)


def herm_ip(a, v):
    """a^dagger v  (exact)."""
    s = ZERO
    for i in range(3):
        s = eadd(s, emul(econj(a[i]), v[i]))
    return s


def is_zero_vec(v):
    return all(z == ZERO for z in v)


def parallel(u, v):
    # u, v nonzero; parallel iff u x v == 0 (cross product without conj)
    c = cross_conj(u, v)
    return is_zero_vec(c)


# ---------------------------------------------------------------- configuration
def build_rays():
    settings = []
    settings.append([tuple(ONE if i == j else ZERO for i in range(3)) for j in range(3)])
    for b in range(6):
        B = []
        for k in range(3):
            B.append((ONE, wpow(k), emul(wpow(2 * k), zpow(b))))
        settings.append(B)
    return settings


def build():
    settings = build_rays()
    m = len(settings)
    rays = [r for B in settings for r in B]
    slot = [(x, o) for x in range(m) for o in range(3)]
    # sanity: each setting orthogonal (exact)
    for B in settings:
        for a, b in itertools.combinations(B, 2):
            assert herm_ip(a, b) == ZERO
    # distinct rays
    distinct = []
    for a in rays:
        if not any(parallel(a, c) for c in distinct):
            distinct.append(a)
    # lines: common perpendiculars of pairs of non-parallel rays
    lines = []
    for a, b in itertools.combinations(rays, 2):
        if parallel(a, b):
            continue
        v = cross_conj(a, b)
        assert not is_zero_vec(v)
        if not any(parallel(v, u) for u in lines):
            lines.append(v)
    words = list(itertools.product(range(3), repeat=m))
    NW = len(words)
    Wa = np.array(words)
    fix = np.zeros((len(rays), NW), dtype=bool)
    for s, (x, o) in enumerate(slot):
        fix[s] = Wa[:, x] == o
    inc = []
    line_masks = []
    for v in lines:
        I = [s for s, a in enumerate(rays) if herm_ip(a, v) == ZERO]
        inc.append(I)
        mk = np.zeros(NW, dtype=bool)
        for s in I:
            mk |= fix[s]
        line_masks.append(mk)
    plane_masks = []
    plane_slots = []
    for a in distinct:
        S_ = [s for s, r in enumerate(rays) if parallel(a, r)]
        plane_slots.append(S_)
        mk = np.zeros(NW, dtype=bool)
        for s in S_:
            mk |= fix[s]
        plane_masks.append(mk)
    masks = np.array(line_masks + plane_masks)
    return dict(settings=settings, rays=rays, slot=slot, distinct=distinct, lines=lines,
                inc=inc, plane_slots=plane_slots, masks=masks, words=Wa, fix=fix)


def ray_index(rays, v):
    for s, a in enumerate(rays):
        if parallel(a, v):
            return s
    return None


def symmetry_group(D):
    rays, slot, lines, distinct = D['rays'], D['slot'], D['lines'], D['distinct']
    m = 7
    out = []
    seen = set()
    for P in itertools.permutations(range(3)):
        for a in range(6):
            for b in range(6):
                ph = [ONE, zpow(a), zpow(b)]
                for cj in (False, True):
                    def act(v):
                        u = [econj(z) for z in v] if cj else list(v)
                        u = [emul(ph[i], u[i]) for i in range(3)]
                        # permutation: (P v)_i = v_{P[i]}
                        return tuple(u[P[i]] for i in range(3))
                    img = []
                    ok = True
                    for r in rays:
                        t = ray_index(rays, act(r))
                        if t is None:
                            ok = False
                            break
                        img.append(t)
                    if not ok:
                        continue
                    xmap = {}
                    for s, t in enumerate(img):
                        if xmap.setdefault(slot[s][0], slot[t][0]) != slot[t][0]:
                            ok = False
                            break
                    if not ok or len(set(xmap.values())) != m:
                        continue
                    # word permutation
                    Wa = D['words']
                    newW = np.empty_like(Wa)
                    for s, t in enumerate(img):
                        x, o = slot[s]
                        x2, o2 = slot[t]
                        sel = Wa[:, x] == o
                        newW[sel, x2] = o2
                    widx = np.ravel_multi_index(newW.T, (3,) * m)
                    key = tuple(widx.tolist())
                    if key in seen:
                        continue
                    seen.add(key)
                    gp = []
                    for v in lines:
                        u = act(v)
                        t = [h for h, w_ in enumerate(lines) if parallel(w_, u)]
                        assert len(t) == 1
                        gp.append(t[0])
                    for a_ in distinct:
                        u = act(a_)
                        t = [h for h, w_ in enumerate(distinct) if parallel(w_, u)]
                        assert len(t) == 1
                        gp.append(len(lines) + t[0])
                    out.append(dict(P=P, phase=(a, b), conj=cj, word_perm=widx, gen_perm=np.array(gp)))
    return out


def main():
    D = build()
    print('settings', len(D['settings']), 'rays', len(D['rays']), 'distinct rays', len(D['distinct']),
          'lines', len(D['lines']), 'generators', len(D['masks']))
    from collections import Counter
    print('line incidence profile', Counter(len(I) for I in D['inc']))
    grp = symmetry_group(D)
    print('group order', len(grp))
    # check group maps masks to masks (as sets)
    masks = D['masks']
    for g in grp:
        wp, gp = g['word_perm'], g['gen_perm']
        for k in range(len(masks)):
            img = np.zeros(masks.shape[1], dtype=bool)
            img[wp[masks[k]]] = True
            assert np.array_equal(img, masks[gp[k]])
    print('group action on masks verified')
    # compare with the configuration file used by the track (read-only input)
    ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
    cfgfile = os.path.join(ROOT, 'attack', 'povm', 'families', 'data', 'cfg_queue1.json')
    cfgs = json.load(open(cfgfile))
    c = [x for x in cfgs if x['name'] == 'mubF6_s6:000|001|002|003|004|005'][0]
    al = [[np.array([complex(*z) for z in v]) for v in B] for B in c['alice']]
    print('json settings', len(al))
    mine = [vec_complex(r) / np.linalg.norm(vec_complex(r)) for r in D['rays']]
    theirs = [v / np.linalg.norm(v) for B in al for v in B]
    ok = len(theirs) == len(mine) and all(abs(abs(np.vdot(a, b)) - 1) < 1e-9 for a, b in zip(mine, theirs))
    print('rays match JSON in order (up to phase):', ok)
    np.savez_compressed(os.path.join(HERE, 'cfg_exact.npz'), masks=masks,
                        line_vecs=np.array([vec_complex(v) / np.linalg.norm(vec_complex(v)) for v in D['lines']]),
                        ray_vecs=np.array(mine),
                        distinct_vecs=np.array([vec_complex(v) / np.linalg.norm(vec_complex(v)) for v in D['distinct']]),
                        word_perms=np.array([g['word_perm'] for g in grp]),
                        gen_perms=np.array([g['gen_perm'] for g in grp]),
                        line_inc=np.array([len(I) for I in D['inc']]),
                        line_settings=np.array([len(set(D['slot'][s][0] for s in I)) for I in D['inc']]),
                        line_exact=np.array([[list(z) for z in v] for v in D['lines']]),
                        rays_match_json=ok)
    json.dump({'n_rays': len(D['rays']), 'n_distinct': len(D['distinct']), 'n_lines': len(D['lines']),
               'n_generators': int(len(masks)), 'group_order': len(grp), 'rays_match_json': bool(ok),
               'line_incidence_profile': {str(k): v for k, v in Counter(len(I) for I in D['inc']).items()},
               'group_elements': [{'P': list(g['P']), 'phase_exponents_zeta': list(g['phase']), 'conj': g['conj']} for g in grp]},
              open(os.path.join(HERE, 'cfg_exact_summary.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
