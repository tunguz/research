#!/usr/bin/env python3
"""Independent enumeration of the Fourier phase-copy orbits (stdlib only),
to check the bookkeeping of claim C2:
  * the twelfth-root size-3 family has exactly 50 orbits; the 49 certified
    configurations plus the 4-MUB set represent all of them, one each;
  * the sixth-root family (sizes 2..6) has 50 orbits; the 20 certified ones
    are pairwise inequivalent, with sizes 2/3/4/5/6 = 3/5/6/4/2.
Implementation works on RAYS (exponent vectors of zeta12 = exp(2 pi i/12)),
not on the track's exponent normal forms: a phase-copy basis is the frozenset
of its three rays, each ray normalised by its first coordinate.
Symmetries (all physical, fixing the standard basis setwise):
  diagonal unitaries diag(z^t) (z = exp(2 pi i/N)), coordinate permutations,
  complex conjugation (antiunitary).
Additionally, every group element is checked to map the phase-copy basis set
onto itself.
Run: python3 -B enum_orbits_c2.py <wcert_fourier.json> <cfg_mubF6.json> <cfg_mubF12_s3.json> <out.json>
"""
import itertools
import json
import sys


def norm_ray(n):
    return tuple((x - n[0]) % 12 for x in n)


def basis_of(e, N):
    s = 12 // N
    return frozenset(norm_ray((s * e[0], s * e[1] + 4 * k, s * e[2] + 8 * k)) for k in range(3))


def all_bases(N):
    return sorted({basis_of((0, a, b), N) for a in range(N) for b in range(N)}, key=lambda B: sorted(B))


def group(N):
    s = 12 // N
    G = []
    for t1 in range(N):
        for t2 in range(N):
            for perm in itertools.permutations(range(3)):
                for cj in (1, -1):
                    G.append((s * t1, s * t2, perm, cj))
    return G


def act_ray(g, n):
    t1, t2, perm, cj = g
    m = (n[0], (n[1] + t1) % 12, (n[2] + t2) % 12)          # diag(1, z^t1, z^t2)
    m = tuple(m[perm[i]] for i in range(3))                  # permutation
    m = tuple((cj * x) % 12 for x in m)                      # conjugation
    return norm_ray(m)


def act_basis(g, B):
    return frozenset(act_ray(g, r) for r in B)


def key_of(subset):
    return tuple(sorted(tuple(sorted(B)) for B in subset))


def canon(subset, G):
    """canonical key = minimum over the group (used only for the ~100 named representatives)."""
    return min(key_of([act_basis(g, B) for B in subset]) for g in G)


def orbit_count(B, G, s):
    """orbits of s-subsets of the basis list B: orbit marking with the group acting as
    permutations of basis indices (each orbit is generated in full and marked)."""
    idx = {b: i for i, b in enumerate(B)}
    perms = {tuple(idx[act_basis(g, b)] for b in B) for g in G}
    seen = set()
    n = 0
    for sub in itertools.combinations(range(len(B)), s):
        if sub in seen:
            continue
        n += 1
        for p in perms:
            seen.add(tuple(sorted(p[i] for i in sub)))
    return n, len(perms)


def bases_from_code_list(codes, N):
    return [basis_of(tuple(int(ch) for ch in c), N) for c in codes]


def main():
    certs = json.load(open(sys.argv[1]))
    cfg6 = [c['name'] for c in json.load(open(sys.argv[2]))]
    cfg12 = [c['name'] for c in json.load(open(sys.argv[3]))]
    out = {}
    for N, sizes, cfgnames in ((12, [3], cfg12), (6, [2, 3, 4, 5, 6], cfg6)):
        B = all_bases(N)
        G = group(N)
        Bset = set(B)
        closed = all(act_basis(g, b) in Bset for g in G for b in B)
        res = {'n_bases': len(B), 'group_order_nominal': len(G), 'group_closed_on_bases': closed}
        orbit_of = {}
        counts = {}
        for s in sizes:
            counts[s], res['distinct_basis_permutations'] = orbit_count(B, G, s)
        res['orbits_by_size'] = counts
        # representatives from the cfg file: canonical keys, distinctness and coverage
        rep_keys = {}
        for nm in cfgnames:
            fam, codes = nm.split(':')
            codes = codes.split('|')
            bs = bases_from_code_list(codes, N)
            assert len(set(bs)) == len(bs), nm
            rep_keys[nm] = canon(bs, G)
        res['cfg_reps'] = len(rep_keys)
        res['cfg_reps_pairwise_inequivalent'] = len(set(rep_keys.values())) == len(rep_keys)
        res['cfg_reps_cover_all_orbits'] = len(set(rep_keys.values())) == sum(counts.values())
        cert_names = [n for n in certs if n.startswith('mubF%d_' % N)]
        res['n_certified'] = len(cert_names)
        res['certified_in_cfg'] = all(n in rep_keys for n in cert_names)
        res['certified_pairwise_inequivalent'] = len({rep_keys[n] for n in cert_names}) == len(cert_names)
        by_size = {}
        for n in cert_names:
            s = int(n.split(':')[0].split('_s')[1])
            by_size[s] = by_size.get(s, 0) + 1
        res['certified_by_size'] = dict(sorted(by_size.items()))
        uncert = sorted(n for n in rep_keys if n not in certs)
        res['uncertified_reps'] = uncert
        if N == 12:
            # the 4-MUB set: std + F + diag(1,1,w)F + diag(1,1,w^2)F, w = z12^4
            mub = canon([basis_of((0, 0, 0), 12), basis_of((0, 0, 4), 12), basis_of((0, 0, 8), 12)], G)
            res['uncertified_is_exactly_4MUB'] = (len(uncert) == 1 and rep_keys[uncert[0]] == mub)
        out['N%d' % N] = res
        print('N', N, json.dumps(res), flush=True)
    json.dump(out, open(sys.argv[4], 'w'), indent=1)


if __name__ == '__main__':
    main()
