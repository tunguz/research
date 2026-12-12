#!/usr/bin/env python3
"""Independent bookkeeping checks for claim C2 (track F3), written for the audit.

1. Re-enumerate the Fourier phase-copy orbits (std basis + diag(z^e)F, e in S,
   z = exp(2 pi i/N)) under translations, coordinate permutations and complex
   conjugation by union-find (own canonicalisation, no track code), count
   orbits per (N, size) and map every configuration name of the track to its
   orbit.
2. Check that the 69 certified names are 69 distinct orbits: N=12 size 3 all
   except the 4-MUB orbit, N=6 sizes 2..6 with counts 3/5/6/4/2.
3. Monotonicity consistency (W(sub) is contained in W(super)): no certified
   W-empty configuration may contain, up to a monomial symmetry, a
   configuration whose every word is excludable at G = I (I in W), as listed
   by the track's own numerical classification (wclass.json) or by round one
   (the all-six seven-basis configuration).
4. Same-configuration consistency between the N=6 and N=12 lists.
Writes orbit_check.json next to this script.
"""
import itertools
import json
import os

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
OUT = os.path.dirname(os.path.abspath(__file__))


def canon_e(e, N):
    t = N // 3
    best = None
    for c in range(N):
        for k in range(3):
            f = ((e[0] + c) % N, (e[1] + c + k * t) % N, (e[2] + c + 2 * k * t) % N)
            if best is None or f < best:
                best = f
    return best


def group_maps(N):
    """all group elements as functions on exponent vectors (before canonicalisation)."""
    gs = []
    for perm in itertools.permutations(range(3)):
        for cj in (1, -1):
            for t1 in range(N):
                for t2 in range(N):
                    gs.append((perm, cj, t1, t2))
    return gs


def apply(g, e, N):
    perm, cj, t1, t2 = g
    f = tuple((cj * e[perm[i]]) % N for i in range(3))
    return (f[0], (f[1] + t1) % N, (f[2] + t2) % N)


def parse(name):
    fam, codes = name.split(':')
    N = int(fam[4:fam.index('_')])
    es = []
    for c in codes.split('|'):
        e = (int(c[0]), int(c[1]), int(c[2:]))
        assert '%d%d%d' % e == c
        es.append(e)
    return N, es


class UF:
    def __init__(self):
        self.p = {}

    def find(self, x):
        self.p.setdefault(x, x)
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, a, b):
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            self.p[ra] = rb


def enumerate_orbits(N, sizes):
    els = sorted({canon_e((0, a, b), N) for a in range(N) for b in range(N)})
    idx = {e: i for i, e in enumerate(els)}
    gens = [((1, 0, 2), 1, 0, 0), ((1, 2, 0), 1, 0, 0), ((0, 1, 2), -1, 0, 0),
            ((0, 1, 2), 1, 1, 0), ((0, 1, 2), 1, 0, 1)]
    gperm = [[idx[canon_e(apply(g, e, N), N)] for e in els] for g in gens]
    out = {}
    for s in sizes:
        uf = UF()
        for S in itertools.combinations(range(len(els)), s):
            uf.find(S)
            for gp in gperm:
                uf.union(S, tuple(sorted(gp[i] for i in S)))
        roots = {}
        for S in itertools.combinations(range(len(els)), s):
            roots.setdefault(uf.find(S), []).append(S)
        out[s] = (uf, len(roots))
    return els, idx, out


def main():
    res = {}
    cfgnames = []
    for f in ('cfg_mubF6.json', 'cfg_mubF12_s3.json'):
        cfgnames += [c['name'] for c in json.load(open(os.path.join(FAM, 'data', f)))]
    certs = json.load(open(os.path.join(FAM, 'data', 'wcert_fourier.json')))
    wcl = json.load(open(os.path.join(FAM, 'data', 'wclass.json')))
    # 1. enumeration
    orbit_of = {}
    counts = {}
    for N, sizes in ((6, [2, 3, 4, 5, 6]), (12, [3])):
        els, idx, out = enumerate_orbits(N, sizes)
        res['n_elements_N%d' % N] = len(els)
        for s in sizes:
            uf, n = out[s]
            counts['N%d_s%d' % (N, s)] = n
            for nm in cfgnames:
                NN, es = parse(nm)
                if NN == N and len(es) == s:
                    key = tuple(sorted(idx[canon_e(e, N)] for e in es))
                    assert len(set(key)) == s, nm
                    orbit_of[nm] = ('N%d_s%d' % (N, s), uf.find(key))
    res['orbit_counts'] = counts
    per_family = {}
    for nm, o in orbit_of.items():
        per_family.setdefault(o[0], set()).add(o[1])
    res['cfg_names_distinct_orbits'] = {k: len(v) for k, v in per_family.items()}
    res['cfg_names_one_per_orbit'] = all(len(per_family[k]) == counts[k] for k in counts) and \
        len(orbit_of) == len(cfgnames) == sum(counts.values())
    # 2. certified set
    cert_names = [n for n, c in certs.items() if c.get('ok')]
    from collections import Counter
    res['certified_by_family'] = dict(Counter(orbit_of[n][0] for n in cert_names))
    res['certified_distinct_orbits'] = len({orbit_of[n] for n in cert_names})
    n12 = [n for n in cfgnames if n.startswith('mubF12_s3')]
    res['N12_not_certified'] = sorted(set(n12) - set(cert_names))
    # is the uncertified N=12 orbit the 4-MUB orbit (0,0,0),(0,0,4),(0,0,8)?
    mub = tuple(sorted(canon_e(e, 12) for e in ((0, 0, 0), (0, 0, 4), (0, 0, 8))))
    unc = res['N12_not_certified']
    res['N12_uncertified_is_4MUB'] = (len(unc) == 1 and
                                      orbit_of[unc[0]] == orbit_of.get('mubF12_s3:000|004|008'))
    # 3. monotonicity: map all to N=12 exponent vectors (precomputed group table)
    G12 = group_maps(12)
    els12 = sorted({canon_e((0, a, b), 12) for a in range(12) for b in range(12)})
    i12 = {e: i for i, e in enumerate(els12)}
    gtab = [[i12[canon_e(apply(g, e, 12), 12)] for e in els12] for g in G12]

    def to12(nm):
        N, es = parse(nm)
        return frozenset(i12[canon_e(tuple((12 // N) * x for x in e), 12)] for e in es)
    iw = [n for n, r in wcl.items() if r.get('I_in_W')] + ['mubF6_s6:000|001|002|003|004|005']
    res['n_configs_with_I_in_W_used'] = len(iw)
    viol = []
    for c in cert_names:
        C = to12(c)
        for d in iw:
            D = to12(d)
            if len(D) > len(C):
                continue
            for gt in gtab:
                if all(gt[e] in C for e in D):
                    viol.append((c, d))
                    break
    res['monotonicity_violations'] = viol
    # 4. equal configurations across lists must have equal W type
    allnames = sorted(wcl) + ['mubF6_s6:000|001|002|003|004|005']
    wt = {n: wcl[n]['W_type'] for n in wcl}
    wt['mubF6_s6:000|001|002|003|004|005'] = 'I in W (round one)'
    key = {}
    canon_key = {}
    for n in allnames:
        C = to12(n)
        best = min(tuple(sorted(gt[e] for e in C)) for gt in gtab)
        canon_key[n] = best
        key.setdefault(best, []).append(n)
    clashes = []
    for k, ns in key.items():
        if len(ns) > 1:
            types = {('empty' if wt[n] == 'empty' else 'I_in_W') for n in ns}
            if len(types) > 1:
                clashes.append(ns)
    res['same_configuration_groups'] = [ns for ns in key.values() if len(ns) > 1]
    res['same_configuration_W_type_clashes'] = clashes
    # 5. perturbed-basis negative controls of indep_verify_wcert.py that still verified:
    #    identify the perturbed configuration and its W type (must not be I in W)
    pert = ['mubF12_s3:000|001|010', 'mubF12_s3:000|001|011', 'mubF12_s3:000|001|020', 'mubF12_s3:000|001|021',
            'mubF12_s3:000|002|006', 'mubF12_s3:000|002|016', 'mubF12_s3:000|002|020', 'mubF12_s3:000|002|021',
            'mubF12_s3:000|002|022', 'mubF12_s3:000|003|012', 'mubF12_s3:000|006|021', 'mubF12_s3:000|012|021',
            'mubF6_s3:000|001|010', 'mubF6_s4:000|001|002|011', 'mubF6_s4:000|001|003|010',
            'mubF6_s4:000|001|010|013', 'mubF6_s5:000|001|002|011|014', 'mubF6_s5:000|001|003|004|010',
            'mubF6_s6:000|001|002|011|012|014']
    pr = {}
    for n in pert:
        N, es = parse(n)
        e = es[-1]
        es2 = es[:-1] + [(e[0], e[1], (e[2] + 1) % N)]
        C = frozenset(i12[canon_e(tuple((12 // N) * x for x in ee), 12)] for ee in es2)
        best = min(tuple(sorted(gt[x] for x in C)) for gt in gtab)
        same = key.get(best, [])
        pr[n] = {'perturbed_set_N%d' % N: es2, 'equivalent_listed_configs': same,
                 'their_W_types': [wt[x] for x in same]}
    res['perturbed_controls_identified'] = pr
    res['perturbed_controls_in_I_in_W_orbit'] = [n for n, v in pr.items()
                                                 if any(t != 'empty' for t in v['their_W_types'])]
    print(json.dumps(res, indent=1))
    json.dump(res, open(os.path.join(OUT, 'orbit_check.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
