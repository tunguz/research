#!/usr/bin/env python3
"""Mutation / sensitivity controls for check_bound.py logic (P435 and I36), plus an
independent count of the inclusion-minimal heavy cliques of the unrefuted-pair graph.
Each mutation must make the claimed bound FAIL (max unrefuted weight > U)."""
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from zgeom import Config, rays_from_exponents, herm_from_cert, herm_conj, trace, vconj  # noqa

SRC = os.path.join(HERE, '..', '..', '..', 'e57', 'unresolved')


class _Exceeded(Exception):
    pass


def maxweight(cfg, words, wts, Hs, U=None):
    """max weight of an unrefuted subset; if U is given, stop as soon as weight > U
    and return the string 'exceeds U (bound fails)'."""
    try:
        return _maxweight(cfg, words, wts, Hs, U)
    except _Exceeded as e:
        return 'exceeds U=%d (found unrefuted weight %s): bound fails' % (U, e.args[0])


def _maxweight(cfg, words, wts, Hs, U):
    oks = []
    for H in Hs:
        oks.append(cfg.ok_mask(H) if trace(H) < 0 else 0)
    nc = len(oks)
    ALL = (1 << nc) - 1
    notok = [0] * cfg.ngen
    for c, m in enumerate(oks):
        for g in range(cfg.ngen):
            if not (m >> g & 1):
                notok[g] |= 1 << c
    gam = [cfg.gamma_word(w) for w in words]
    memo = {}

    def refuted(g):
        r = memo.get(g)
        if r is None:
            u = 0
            x = g
            while x:
                low = x & -x
                u |= notok[low.bit_length() - 1]
                x ^= low
            r = (u != ALL) or cfg.rank_le2(g)
            memo[g] = r
        return r
    n = len(words)
    best = [0]

    def dfs(g, cand, w):
        best[0] = max(best[0], w)
        if U is not None and w > U:
            raise _Exceeded(w)
        x = cand
        while x:
            low = x & -x
            j = low.bit_length() - 1
            x ^= low
            g2 = g & gam[j]
            if not refuted(g2):
                dfs(g2, x, w + wts[j])
    dfs((1 << cfg.ngen) - 1, (1 << n) - 1, 0)
    return best[0]


def minimal_heavy_cliques(cfg, words, wts, Hs, U):
    """unrefuted-pair graph from the certificates, then all inclusion-minimal cliques
    of weight > U (minimal: dropping the lightest member gives weight <= U)."""
    oks = [cfg.ok_mask(H) for H in Hs]
    gam = [cfg.gamma_word(w) for w in words]
    n = len(words)

    def ref(g):
        return any((g & ~m) == 0 for m in oks) or cfg.rank_le2(g)
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if not ref(gam[i] & gam[j]):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    out = []

    def rec(C, cand, w):
        if w > U:
            if w - min(wts[i] for i in C) <= U:
                out.append(list(C))
            return
        x = cand
        while x:
            low = x & -x
            j = low.bit_length() - 1
            x ^= low
            rec(C + [j], x & adj[j], w + wts[j])
    rec([], (1 << n) - 1, 0)
    # every listed minimal heavy clique must be refuted
    unref = []
    for C in out:
        g = (1 << cfg.ngen) - 1
        for i in C:
            g &= gam[i]
        if not ref(g):
            unref.append(C)
    sizes = {}
    for C in out:
        sizes[len(C)] = sizes.get(len(C), 0) + 1
    return {'n_minimal_heavy_cliques': len(out), 'size_histogram': sizes, 'unrefuted': len(unref)}


def main():
    res = {}
    random.seed(12345)
    for fname in ['cert_P435.json', 'cert_I36.json']:
        d = json.load(open(os.path.join(SRC, fname)))
        R = rays_from_exponents(d['bases'])
        cfg = Config(R)
        words = [tuple(w) for w in d['test_set']]
        wts = [int(t) for t in d.get('weights', [1] * len(words))]
        U = d.get('U', d.get('k', 2) - 1)
        Hs = [herm_from_cert(h) for h in d['certs']]
        r = {'U': U, 'original': maxweight(cfg, words, wts, Hs, U)}
        # M1: conjugated rays, certificates not conjugated (wrong convention)
        cfgc = Config([vconj(v) for v in R])
        r['M1_conj_rays_only'] = maxweight(cfgc, words, wts, Hs, U)
        # M1b: conjugated rays AND conjugated certificates (must equal original)
        r['M1b_conj_rays_and_certs'] = maxweight(cfgc, words, wts, [herm_conj(H) for H in Hs], U)
        # M2: add 1 to every diagonal entry of every certificate's (0,0) entry ... break tightness
        def bump(h, k, delta):
            h = list(h)
            h[k] += delta
            return h
        r['M2_offdiag_x01_plus1'] = maxweight(cfg, words, wts,
                                              [herm_from_cert(bump(h, 3, 1)) for h in d['certs']], U)
        r['M3_diag_h00_minus1'] = maxweight(cfg, words, wts,
                                            [herm_from_cert(bump(h, 0, -1)) for h in d['certs']], U)
        # M4: keep a random half of the certificates
        idx = random.sample(range(len(Hs)), len(Hs) // 2)
        r['M4_random_half'] = maxweight(cfg, words, wts, [Hs[i] for i in idx], U)
        # M5: negate trace sign (H -> H + c I with c making trace >= 0) -> all rejected
        r['M5_trace_made_nonneg'] = maxweight(
            cfg, words, wts,
            [herm_from_cert(bump(bump(bump(h, 0, -sum(h[:3]) // 3 + 1), 1, -sum(h[:3]) // 3 + 1), 2,
                                 -sum(h[:3]) // 3 + 1)) for h in d['certs']], U)
        # M6: swap two Alice rays inside basis 5 (relabels words): bound should still be a
        # valid statement about a DIFFERENT word set; just record the value
        if fname == 'cert_P435.json':
            r['minimal_heavy_cliques'] = minimal_heavy_cliques(cfg, words, wts, Hs, U)
        res[fname] = r
        print(fname, json.dumps(r), flush=True)
    json.dump(res, open(os.path.join(HERE, 'res_mutations.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
