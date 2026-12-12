#!/usr/bin/env python3
"""Independent exact re-check of the G = I lower bounds of track E1
(E57 six-basis orbit [10,11,12,14,16,19]).

Only the numerical INPUT of the track's certificate files is used: the bases
(sixth-root exponents), the test set, the weights, and the integer Hermitian
matrices.  Everything else (library order, generators, eligibility, exact
validity of every matrix on every generator, refutation of word sets, the
combinatorial maximum) is recomputed here with independent code.

Logic: a word set Q of the test set S is REFUTED if its eligible generator set
E(Q) is contained in the OK-set of some matrix H with Tr H < 0 (or spans at most
a plane).  Refutation is upward monotone (E shrinks).  A depth-first search in
increasing word order enumerates EVERY unrefuted subset of S (all its prefixes
are unrefuted), so the maximum weight over unrefuted subsets bounds the weight
any single Bob POVM at G = I can exclude.  Then #settings >= W(S)/maxw.

usage: python3 check_bound.py CERT.json [node_cap] [--list-incompat]
"""
import json
import sys
import time
from fractions import Fraction

sys.path.insert(0, __import__('os').path.dirname(__file__))
from zgeom import (e57_library, rays_from_exponents, Config, herm_from_cert, trace, parallel,
                   vconj)


def library_match(bases_exp, idx):
    rays, bases = e57_library()
    info = {'n_rays': len(rays), 'n_bases': len(bases)}
    listed = rays_from_exponents(bases_exp)

    def find(v):
        hits = [i for i, r in enumerate(rays) if parallel(v, r)]
        assert len(hits) == 1
        return hits[0]
    direct = []
    conjm = []
    for x in range(6):
        trip = sorted(find(listed[3 * x + o]) for o in range(3))
        tripc = sorted(find(vconj(listed[3 * x + o])) for o in range(3))
        direct.append(tuple(trip) == tuple(bases[idx[x]]))
        conjm.append(tuple(tripc) == tuple(bases[idx[x]]))
    # also: which library indices are the listed bases (as sets)
    lib_index = []
    lib_index_conj = []
    for x in range(6):
        trip = tuple(sorted(find(listed[3 * x + o]) for o in range(3)))
        tripc = tuple(sorted(find(vconj(listed[3 * x + o])) for o in range(3)))
        lib_index.append(bases.index(trip))
        lib_index_conj.append(bases.index(tripc))
    info.update({'listed_equals_library_bases': all(direct),
                 'listed_conj_equals_library_bases': all(conjm),
                 'listed_library_indices': lib_index,
                 'listed_conj_library_indices': lib_index_conj})
    return info


def main():
    path = sys.argv[1]
    cap = int(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[2].isdigit() else 50_000_000
    out = {'file': path}
    t0 = time.time()
    d = json.load(open(path))
    out['library'] = library_match(d['bases'], d['basis_library_indices'])
    print('library:', out['library'], flush=True)
    cfg = Config(rays_from_exponents(d['bases']))
    inc_sizes = {}
    for inc in cfg.line_inc:
        inc_sizes[len(inc)] = inc_sizes.get(len(inc), 0) + 1
    out['geometry'] = {'lines': cfg.nlines, 'planes': 18, 'line_incidence_histogram': inc_sizes,
                       'parallel_ray_pairs': cfg.n_parallel_pairs,
                       'cross_basis_orthogonal_pairs': cfg.cross_orth}
    print('geometry:', out['geometry'], flush=True)

    words = [tuple(w) for w in d['test_set']]
    n = len(words)
    assert len(set(words)) == n, 'duplicate words'
    assert all(len(w) == 6 and all(0 <= t <= 2 for t in w) for w in words)
    if 'weights' in d:
        wts = [int(t) for t in d['weights']]
    else:
        wts = [1] * n
    assert len(wts) == n and all(t > 0 for t in wts)
    W = sum(wts)
    U_claim = d.get('U', d.get('k', 2) - 1)
    out['test_set'] = {'n_words': n, 'total_weight': W, 'U_claimed': U_claim,
                       'weight_histogram': {str(k): wts.count(k) for k in sorted(set(wts))}}
    print('test set:', out['test_set'], flush=True)

    # certificates
    certs = d['certs']
    ok = []
    bad_trace = 0
    for h in certs:
        H = herm_from_cert(h)
        if trace(H) >= 0:
            bad_trace += 1
            ok.append(0)        # unusable
            continue
        ok.append(cfg.ok_mask(H))
    nc = len(certs)
    ALL = (1 << nc) - 1
    notok = [0] * cfg.ngen
    for c in range(nc):
        m = ok[c]
        for g in range(cfg.ngen):
            if not (m >> g & 1):
                notok[g] |= 1 << c
    out['certificates'] = {'n': nc, 'trace_nonnegative_rejected': bad_trace,
                           'time_s': round(time.time() - t0, 1)}
    print('certificates:', out['certificates'], flush=True)

    gam = [cfg.gamma_word(w) for w in words]
    memo = {}
    stats = {'rank_refutations': 0, 'cert_refutations': 0}

    def refuted(g):
        r = memo.get(g)
        if r is not None:
            return r
        u = 0
        x = g
        while x:
            low = x & -x
            u |= notok[low.bit_length() - 1]
            if u == ALL:
                break
            x ^= low
        if u != ALL:
            r = True
            stats['cert_refutations'] += 1
        elif cfg.rank_le2(g):
            r = True
            stats['rank_refutations'] += 1
        else:
            r = False
        memo[g] = r
        return r

    # singletons must be unrefuted (each word is excludable at G = I): sanity of certs
    single_refuted = [i for i in range(n) if refuted(gam[i])]
    out['singletons_refuted'] = len(single_refuted)
    print('singletons refuted (must be 0):', len(single_refuted), flush=True)

    # pair graph
    compat = [0] * n
    npairs_ref = 0
    for i in range(n):
        for j in range(i + 1, n):
            if refuted(gam[i] & gam[j]):
                npairs_ref += 1
            else:
                compat[i] |= 1 << j
                compat[j] |= 1 << i
    npairs = n * (n - 1) // 2
    out['pairs'] = {'total': npairs, 'refuted': npairs_ref, 'unrefuted': npairs - npairs_ref}
    print('pairs:', out['pairs'], flush=True)
    if 'incompatible_pairs' in d:
        listed = d['incompatible_pairs']
        miss = [p for p in listed if (compat[p[0]] >> p[1]) & 1]
        out['listed_incompatible_pairs'] = {'n': len(listed), 'not_refuted_here': len(miss)}
        print('listed incompatible pairs:', out['listed_incompatible_pairs'], flush=True)

    # DFS over all unrefuted subsets
    best = [0, None]
    size_hist = {}
    nodes = [0]
    capped = [False]

    def dfs(T, g, cand, wsum):
        nodes[0] += 1
        size_hist[len(T)] = size_hist.get(len(T), 0) + 1
        if wsum > best[0]:
            best[0] = wsum
            best[1] = list(T)
        if nodes[0] >= cap:
            capped[0] = True
            return
        x = cand
        while x:
            low = x & -x
            j = low.bit_length() - 1
            x ^= low
            g2 = g & gam[j]
            if refuted(g2):
                continue
            # candidates beyond j compatible with j
            dfs(T + [j], g2, x & compat[j], wsum + wts[j])
            if capped[0]:
                return

    full = 0
    for i in range(n):
        full |= 1 << i
    t1 = time.time()
    dfs([], (1 << cfg.ngen) - 1, full, 0)
    out['dfs'] = {'nodes': nodes[0], 'capped': capped[0], 'unrefuted_subset_size_histogram': size_hist,
                  'max_unrefuted_weight': best[0], 'argmax': best[1],
                  'argmax_words': [list(words[i]) for i in best[1]] if best[1] else None,
                  'memo_size': len(memo), 'time_s': round(time.time() - t1, 1), **stats}
    print('dfs:', out['dfs'], flush=True)
    if not capped[0]:
        maxw = best[0]
        out['verdict'] = {
            'max_weight_excluded_by_one_setting_at_G_I': maxw,
            'matches_claimed_U': maxw <= U_claim,
            'fractional_cover_lower_bound': str(Fraction(W, maxw)),
            'integer_settings_lower_bound': -(-W // maxw),
        }
    else:
        out['verdict'] = 'DFS capped: incomplete'
    print('verdict:', out['verdict'], flush=True)
    out['total_time_s'] = round(time.time() - t0, 1)
    tag = path.split('/')[-1].replace('.json', '')
    with open(__import__('os').path.join(__import__('os').path.dirname(__file__) or '.',
                                         'res_%s.json' % tag), 'w') as f:
        json.dump(out, f, indent=1)


if __name__ == '__main__':
    main()
