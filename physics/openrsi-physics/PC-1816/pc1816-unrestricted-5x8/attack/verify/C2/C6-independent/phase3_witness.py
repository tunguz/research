#!/usr/bin/env python3
"""Phase 3:
 (a) exact witnesses for the claimed 9-orbits: a 9-cover by realizable masks
     with EXPLICIT exact Bob bases over Z[w] (B'-type bases get explicit
     generic vectors), orthonormality (orthogonality) checked exactly, masks
     recomputed from scratch, union = all 729 words.
 (b) cross-check of the three SAT verdicts of phase 2 with a different SAT
     solver (Glucose 4) and a different cardinality encoding (totalizer).
"""
import itertools
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c6_check import (build_library, rkey, perp, orth, inner, maximal, bitlist, HERE, Z0)  # noqa

RAYS, BASES = build_library()
GENERIC = [((2, 0), (3, 1), (5, -2)), ((7, 1), (-3, 2), (1, 4)), ((1, 3), (11, 0), (-4, 5))]


def setup(conf):
    m = len(conf)
    alice = [[RAYS[i] for i in BASES[b]] for b in conf]
    words = list(itertools.product(range(3), repeat=m))
    fix = [[0, 0, 0] for _ in range(m)]
    for wi, w in enumerate(words):
        for x in range(m):
            fix[x][w[x]] |= (1 << wi)
    slots = [(x, o, alice[x][o]) for x in range(m) for o in range(3)]
    return alice, words, fix, slots


def mask_of_basis(basis, fix, slots):
    """From scratch: words w such that every Bob outcome b is orthogonal to the
    Alice ray w(x) of some setting x."""
    mk = None
    for b in basis:
        h = 0
        for x, o, a in slots:
            if orth(a, b):
                h |= fix[x][o]
        mk = h if mk is None else (mk & h)
    return mk


def realizable_with_vectors(conf):
    alice, words, fix, slots = setup(conf)
    dvec, dk = [], set()
    for x, o, a in slots:
        k = rkey(a)
        if k not in dk:
            dk.add(k); dvec.append(a)
    L, Lk = [], set()
    for i in range(len(dvec)):
        for j in range(i + 1, len(dvec)):
            p = perp(dvec[i], dvec[j]); k = rkey(p)
            if k not in Lk:
                Lk.add(k); L.append(p)
    cand = {}

    def add(basis, kind):
        mk = mask_of_basis(basis, fix, slots)
        if mk and mk not in cand:
            cand[mk] = (kind, basis)
    for i in range(len(L)):
        for j in range(i + 1, len(L)):
            if orth(L[i], L[j]):
                add((L[i], L[j], perp(L[i], L[j])), 'A')
    for r in L:
        for a in dvec:
            v2 = perp(r, a)
            if v2 is not None:
                add((r, v2, perp(r, v2)), 'B')
    for r in dvec:
        # explicit generic vectors in r-perp: pick the first g giving incidence = direction r only
        for g in GENERIC:
            v2 = perp(r, g)
            v3 = perp(r, v2)
            ok = all(orth(a, v2) == (rkey(a) == rkey(r)) and orth(a, v3) == (rkey(a) == rkey(r))
                     for _, _, a in slots)
            if ok:
                add((r, v2, v3), "B'")
                break
    return cand, fix, slots, len(words)


def sat_cover(masks, nw, k, solver, enc):
    from pysat.card import CardEnc
    from pysat.solvers import Solver
    n = len(masks)
    cont = [[] for _ in range(nw)]
    for j, m in enumerate(masks):
        for b in bitlist(m):
            cont[b].append(j + 1)
    card = CardEnc.atmost(list(range(1, n + 1)), bound=k, top_id=n, encoding=enc)
    with Solver(name=solver, bootstrap_with=card.clauses) as s:
        for c in cont:
            s.add_clause(c)
        r = s.solve()
        return r, ([j for j in range(n) if s.get_model()[j] > 0] if r else None)


def sat_surv(masks, nw, k, maxsurv, solver, enc):
    from pysat.card import CardEnc
    from pysat.solvers import Solver
    n = len(masks)
    cont = [[] for _ in range(nw)]
    for j, m in enumerate(masks):
        for b in bitlist(m):
            cont[b].append(j + 1)
    uvar = [n + 1 + w for w in range(nw)]
    top = n + nw
    c1 = CardEnc.atmost(list(range(1, n + 1)), bound=k, top_id=top, encoding=enc)
    top = max(top, c1.nv)
    c2 = CardEnc.atmost(uvar, bound=maxsurv, top_id=top, encoding=enc)
    with Solver(name=solver, bootstrap_with=c1.clauses + c2.clauses) as s:
        for w in range(nw):
            s.add_clause([uvar[w]] + cont[w])
        return s.solve()


def main():
    from pysat.card import EncType
    from c6_check import config_masks
    out = {'witness9': [], 'sat_crosscheck': []}
    R = [json.loads(l) for l in open(os.path.join(HERE, 'phase2_eval.jsonl'))]
    nine = [tuple(r['idx']) for r in R if r['claim']['min_cons'] == 9]
    for conf in nine:
        cand, fix, slots, nw = realizable_with_vectors(conf)
        masks = list(cand)
        mm = maximal(masks)
        r, ch = sat_cover(mm, nw, 9, 'glucose4', EncType.totalizer)
        rec = {'idx': list(conf), 'n_candidates': len(masks), 'n_maximal': len(mm), 'sat9': r}
        if r:
            chosen = [mm[j] for j in ch]
            bases_used = [cand[mk] for mk in chosen]
            # exact re-verification
            orth_ok = all(orth(u, v) for _, B in bases_used for u, v in itertools.combinations(B, 2))
            nonzero = all(any(z != Z0 for z in v) for _, B in bases_used for v in B)
            cov = 0
            for kind, B in bases_used:
                cov |= mask_of_basis(B, fix, slots)
            rec.update({'n_bases': len(bases_used), 'kinds': [k for k, _ in bases_used],
                        'pairwise_orthogonal_exact': orth_ok, 'nonzero': nonzero,
                        'covers_all_words': cov == (1 << nw) - 1,
                        'bases': [[[list(z) for z in v] for v in B] for _, B in bases_used]})
        # also: 8 bases impossible even with the conservative family? (LP cert in phase 2)
        out['witness9'].append(rec)
        print('9-orbit', conf, {k: rec[k] for k in rec if k != 'bases'}, flush=True)
    # SAT cross-checks
    for r in R:
        conf = tuple(r['idx'])
        if 'sat_cover_le_10' in r or 'sat_surv_le9' in r or 'sat_surv_le10' in r:
            real, free, nw, st = config_masks(RAYS, BASES, conf)
            allm = maximal(real | free)
            rec = {'idx': list(conf)}
            if 'sat_cover_le_10' in r:
                rec['cover_le_10_glucose_tot'] = sat_cover(allm, nw, 10, 'glucose4', EncType.totalizer)[0]
                rec['cover_le_11_glucose_tot'] = sat_cover(allm, nw, 11, 'glucose4', EncType.totalizer)[0]
                rec['phase2_cadical'] = r['sat_cover_le_10']
            if 'sat_surv_le9' in r:
                rec['surv_le9_glucose_tot'] = sat_surv(allm, nw, 6, 9, 'glucose4', EncType.totalizer)
                rec['phase2_surv_le9'] = r['sat_surv_le9']
            if 'sat_surv_le10' in r:
                rec['surv_le10_glucose_tot'] = sat_surv(allm, nw, 6, 10, 'glucose4', EncType.totalizer)
                rec['phase2_surv_le10'] = r['sat_surv_le10']
            out['sat_crosscheck'].append(rec)
            print('crosscheck', rec, flush=True)
    json.dump(out, open(os.path.join(HERE, 'phase3_witness.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
