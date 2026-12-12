#!/usr/bin/env python3
"""Z6 stress check, stage 2.

 A. Controls for the exact invariant and the exact monomial finder
    (exact Fourier unitary, complex conjugation, random exact monomials, cross-class negatives).
 B. Stored float maps of z6c_classes.json applied with own code (rep -> member).
 C. Old classes: own numerical unitary/antiunitary search rep <-> each listed round-one
    configuration; and the round-one result records for those names.
 D. New classes vs every round-one configuration with a stored Alice set that I could find
    (families/data cfg_*.json, all 644 E57 seven-subset orbit reps incl. the 184 evaluated):
    pair-overlap invariant comparison (exact rationals for Z6c, rounded floats for others),
    plus own unitary search on any invariant tie.
Writes stage2.json.  Reads only outside this folder.
"""
import glob
import itertools
import json
import os
import pickle
import random
import sys
import time
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import qex as Q  # noqa: E402
import stage1 as S1  # noqa: E402

ROOT = S1.ROOT
FAM = S1.FAM
PC = S1.PC
SURV = os.path.join(ROOT, 'attack', 'povm', 'survivors')
SEARCH = os.path.join(ROOT, 'search')

TOL = 1e-7


# ---------------------------------------------------------------- numeric helpers (own)
def nrm(v):
    v = np.asarray(v, dtype=complex)
    return v / np.linalg.norm(v)


def same_ray(a, b, tol=1e-8):
    return abs(abs(np.vdot(a, b)) - 1) < tol


def dedup_bases(al):
    out = []
    for B in al:
        B = [nrm(v) for v in B]
        if not any(all(any(same_ray(u, w) for w in C) for u in B) for C in out):
            out.append(B)
    return out


def sets_equal(A, B, tol=1e-7):
    if len(A) != len(B):
        return False
    used = [False] * len(B)
    for X in A:
        ok = False
        for j, Y in enumerate(B):
            if not used[j] and all(any(same_ray(u, w, tol) for w in Y) for u in X):
                used[j] = True
                ok = True
                break
        if not ok:
            return False
    return True


def finv(al, nd=6):
    R = [(i, v) for i, B in enumerate(al) for v in B]
    g = sorted(round(abs(np.vdot(R[x][1], R[y][1])) ** 2, nd)
               for x in range(len(R)) for y in range(x + 1, len(R)) if R[x][0] != R[y][0])
    return (len(al), tuple(g))


def exinv_rounded(inv, nd=6):
    return (inv['m'], tuple(round(float(x), nd) for x in inv['pairs']))


def unitary_search(A, B, tol=1e-7):
    """Own implementation.  Find U unitary or antiunitary (U = V or V K) with U(A) = B as
    sets of bases.  Complete for configurations with >= 1 basis: U maps A's basis 0 to some
    basis j of B; the phases are fixed by anchors.  Returns dict or None."""
    if len(A) != len(B):
        return None
    A0 = A[0]
    RB = [w for Y in B for w in Y]
    for c in (False, True):
        Ac = [[np.conj(v) if c else v for v in X] for X in A]
        # change of frame: express A in the basis A0 (columns), W maps A0[k] -> e_k
        W = np.array([np.conj(nrm(np.conj(v) if c else v)) for v in A0])
        Af = [[W @ v for v in X] for X in Ac]          # A0 -> std
        RA = [v for X in Af for v in X]
        sup = [frozenset(i for i in range(3) if abs(v[i]) > 1e-9) for v in RA]
        full = [k for k, s in enumerate(sup) if len(s) == 3]
        if full:
            anchors = [full[0]]
        else:
            anchors, got = [], []
            for k, s in enumerate(sup):
                if len(s) == 2 and s not in got:
                    anchors.append(k)
                    got.append(s)
                    if len(got) == 2:
                        break
        for j, beta in enumerate(B):
            for perm in itertools.permutations(range(3)):
                U0 = np.array([nrm(beta[perm[k]]) for k in range(3)]).T     # e_k -> beta_perm(k)
                Bf = [[U0.conj().T @ w for w in Y] for Y in B]           # beta -> std frame
                RBf = [w for Y in Bf for w in Y]

                def rec(ai, rel):
                    if ai == len(anchors):
                        ph = [None] * 3
                        ph[0] = 0.0
                        changed = True
                        while changed:
                            changed = False
                            for (i, k), v in rel.items():
                                if ph[i] is not None and ph[k] is None:
                                    ph[k] = ph[i] + v; changed = True
                                elif ph[k] is not None and ph[i] is None:
                                    ph[i] = ph[k] - v; changed = True
                            if not changed and any(p is None for p in ph):
                                ph[[k for k in range(3) if ph[k] is None][0]] = 0.0
                                changed = True
                        D = np.diag(np.exp(1j * np.array(ph)))
                        img = [[D @ v for v in X] for X in Af]
                        if sets_equal(img, Bf, tol):
                            return ph
                        return None
                    r = RA[anchors[ai]]
                    s = [i for i in range(3) if abs(r[i]) > 1e-9]
                    for w in RBf:
                        if any(abs(abs(w[i]) - abs(r[i])) > 1e-7 for i in range(3)):
                            continue
                        rel2 = dict(rel)
                        ok = True
                        for k in s[1:]:
                            v = np.angle((w[k] / r[k]) / (w[s[0]] / r[s[0]]))
                            if (s[0], k) in rel2 and abs(np.exp(1j * (rel2[(s[0], k)] - v)) - 1) > 1e-6:
                                ok = False
                                break
                            rel2[(s[0], k)] = v
                        if not ok:
                            continue
                        res = rec(ai + 1, rel2)
                        if res is not None:
                            return res
                    return None

                ph = rec(0, {})
                if ph is not None:
                    return {'conj': c, 'image_of_basis0': j, 'perm': list(perm), 'phases': ph}
    return None


def main():
    t0 = time.time()
    out = {}
    ex = pickle.load(open(os.path.join(HERE, 'z6c_exact.pkl'), 'rb'))
    cls = json.load(open(os.path.join(PC, 'data', 'z6c_classes.json')))
    num = {nm: [[Q.to_np(r) for r in B] for B in d['al']] for nm, d in ex.items()}
    exal = {nm: [frozenset(B) for B in d['al']] for nm, d in ex.items()}
    exinv = {}
    for c in cls:
        exinv[c['rep']] = S1.invariants(exal[c['rep']])

    # ---------------- A. controls
    F = [[Q.ONE, Q.ONE, Q.ONE], [Q.ONE, Q.OMEGA, Q.mul(Q.OMEGA, Q.OMEGA)], [Q.ONE, Q.mul(Q.OMEGA, Q.OMEGA), Q.OMEGA]]

    def apply_mat(M, r):
        return tuple(Q.add(Q.add(Q.mul(M[i][0], r[0]), Q.mul(M[i][1], r[1])), Q.mul(M[i][2], r[2])) for i in range(3))

    ctrl = {'fourier_unitary_inv_equal': 0, 'conj_inv_equal': 0, 'random_monomial_found': 0, 'n': 0,
            'unitary_search_finds_fourier_image': 0, 'cross_class_monomial_found': 0, 'cross_class_unitary_found': 0,
            'cross_pairs_tested': 0}
    rng = random.Random(1)
    reps = [c['rep'] for c in cls]
    sample = rng.sample(reps, 25)
    for nm in sample:
        A = exal[nm]
        inv0 = S1.inv_key(exinv[nm], 2)
        FA = [frozenset(Q.canon_ray(apply_mat(F, r)) for r in B) for B in A]
        CA = [frozenset(Q.canon_ray(tuple(Q.conj(x) for x in r)) for r in B) for B in A]
        ctrl['n'] += 1
        ctrl['fourier_unitary_inv_equal'] += S1.inv_key(S1.invariants(FA), 2) == inv0
        ctrl['conj_inv_equal'] += S1.inv_key(S1.invariants(CA), 2) == inv0
        # random exact monomial
        P = rng.choice(S1.PERMS)
        cc = rng.choice([False, True])
        D = (Q.zpow(rng.randrange(6)), Q.zpow(rng.randrange(6)), Q.zpow(rng.randrange(6)))
        MA = [frozenset(Q.canon_ray(Q.apply_diag(D, S1.apply_perm_conj(r, P, cc))) for r in B) for B in A]
        rng.shuffle(MA)
        ctrl['random_monomial_found'] += S1.find_monomial_exact(A, MA) is not None
        # numeric unitary search on the Fourier image (non-monomial unitary), conj too
        FAn = [[Q.to_np(r) for r in sorted(B)] for B in FA]
        rng.shuffle(FAn)
        FAc = [[np.conj(v) for v in B] for B in FAn]
        ctrl['unitary_search_finds_fourier_image'] += (unitary_search(num[nm], FAc) is not None)
    # cross-class negatives: same m, closest invariants
    for i in range(30):
        a, b = rng.sample(reps, 2)
        if ex[a]['m'] != ex[b]['m']:
            continue
        ctrl['cross_pairs_tested'] += 1
        ctrl['cross_class_monomial_found'] += S1.find_monomial_exact(exal[a], exal[b]) is not None
        ctrl['cross_class_unitary_found'] += unitary_search(num[a], num[b]) is not None
    out['controls'] = ctrl
    print('controls', ctrl, '%.1fs' % (time.time() - t0), flush=True)

    # exhaustive own unitary search between every pair of class reps with equal m and equal
    # rounded level-0 invariants (there should be none) -- plus a full pairwise unitary search
    # among the 94 new reps restricted to equal multiset of N to std-free data is unnecessary.
    # ---------------- B. stored float maps
    bad = []
    nchk = 0
    for c in cls:
        A = num[c['rep']]
        for mname, mp in c['maps'].items():
            B = num[mname]
            if mp == 'identity':
                ok = sets_equal(A, B)
            else:
                Pm = np.eye(3)[mp['perm']]
                Dm = np.diag(np.exp(1j * np.array(mp['phases'])))
                img = [[Dm @ (Pm @ (np.conj(v) if mp['conj'] else v)) for v in X] for X in A]
                ok = sets_equal(img, B)
            nchk += 1
            if not ok:
                bad.append((c['class'], mname))
    out['stored_maps'] = {'checked': nchk, 'failed': bad}
    print('stored maps', out['stored_maps'], '%.1fs' % (time.time() - t0), flush=True)

    # ---------------- load round-one configurations
    cfgs = {}
    for f in sorted(glob.glob(os.path.join(FAM, 'data', 'cfg_*.json'))):
        for c in json.load(open(f)):
            if ':Z6c_' in c['name']:
                continue
            cfgs.setdefault(c['name'], (os.path.basename(f), c['alice']))
    # result records in families/data
    recs = {}
    for f in sorted(glob.glob(os.path.join(FAM, 'data', '*.jsonl'))):
        for line in open(f):
            try:
                r = json.loads(line)
            except Exception:
                continue
            if isinstance(r, dict) and 'name' in r:
                recs.setdefault(r['name'], []).append((os.path.basename(f), {k: r[k] for k in r if k in ('status', 'lb', 'frac', 'cover', 'result', 'dead', 'W_empty', 'n_unexcl', 'excl_I', 'all_excl', 'lp', 'value', 'err', 'method', 'final', 'bound', 'Wempty', 'nwords_unexcl')}))
    for f in sorted(glob.glob(os.path.join(FAM, 'data', 'cgsym_*.json')) + glob.glob(os.path.join(FAM, 'data', 'farley_*.json'))):
        try:
            r = json.load(open(f))
        except Exception:
            continue
        if isinstance(r, dict) and 'name' in r:
            recs.setdefault(r['name'], []).append((os.path.basename(f), {k: r[k] for k in r if k in ('status', 'lb', 'frac', 'best_lb', 'final_lb', 'converged', 'value')}))
    print('round-one cfgs', len(cfgs), 'names with records', len(recs), '%.1fs' % (time.time() - t0), flush=True)

    # ---------------- C. old classes
    oldres = []
    for c in cls:
        listed = [e['name'] for e in c['evaluated_monomial_equiv']] + [e['name'] for e in c['evaluated_unitary_equiv']]
        if not listed:
            continue
        A = num[c['rep']]
        row = {'class': c['class'], 'rep': c['rep'], 'm': ex[c['rep']]['m'], 'n_members': len(c['members']), 'equiv': []}
        for n in listed:
            f, spec = cfgs[n]
            B = dedup_bases([[np.array([complex(*z) for z in v]) for v in X] for X in spec])
            u = unitary_search(A, B)
            row['equiv'].append({'name': n, 'cfg_file': f, 'found_map': u is not None,
                                 'records': recs.get(n, [])[:3], 'n_records': len(recs.get(n, []))})
        oldres.append(row)
    out['old_classes'] = oldres
    nfail = sum(1 for r in oldres for e in r['equiv'] if not e['found_map'])
    nnorec = sum(1 for r in oldres for e in r['equiv'] if e['n_records'] == 0)
    noclass_rec = [r['class'] for r in oldres if not any(e['n_records'] > 0 and e['found_map'] for e in r['equiv'])]
    print('old classes', len(oldres), 'listed equivalences not re-found:', nfail, 'listed names without records:', nnorec,
          'classes without any verified evaluated equivalent:', noclass_rec, '%.1fs' % (time.time() - t0), flush=True)

    # ---------------- D. new classes vs round-one configurations
    newc = [c for c in cls if not c['evaluated_monomial_equiv'] and not c['evaluated_unitary_equiv']]
    new_inv = {}
    for c in newc:
        new_inv.setdefault(exinv_rounded(exinv[c['rep']]), []).append(c['class'])
    old_inv = {}
    for c in cls:
        if c in newc:
            continue
        old_inv.setdefault(exinv_rounded(exinv[c['rep']]), []).append(c['class'])
    hits = []
    m_hist = {}
    for n, (f, spec) in cfgs.items():
        B = dedup_bases([[np.array([complex(*z) for z in v]) for v in X] for X in spec])
        m_hist[len(B)] = m_hist.get(len(B), 0) + 1
        k = finv(B)
        if k in new_inv:
            hits.append({'name': n, 'file': f, 'classes': new_inv[k], 'has_record': n in recs})
    print('families cfgs scanned', len(cfgs), 'm hist', sorted(m_hist.items()), 'invariant hits with new classes', len(hits), flush=True)
    # E57 seven-subsets: all 644 orbit reps + the 184 evaluated
    sys.path.insert(0, SEARCH)
    import library_sweep as LS  # noqa: E402
    LS.init('e57')
    reps7 = json.load(open(os.path.join(SURV, 'results', 'e57_seven_reps.json')))
    ev7 = [json.loads(l)['idx'] for l in open(os.path.join(SURV, 'results', 'e57_seven.jsonl'))]
    allidx = [tuple(x) for x in reps7['reps']] + [tuple(x) for x in ev7]
    allidx = sorted(set(allidx))
    e57hits = []
    e57_m7 = 0
    for idx in allidx:
        al = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
        al = dedup_bases(al)
        if len(al) == 7:
            e57_m7 += 1
        k = finv(al)
        if k in new_inv:
            e57hits.append({'idx': list(idx), 'classes': new_inv[k], 'evaluated': list(idx) in ev7})
    print('E57 seven-subsets scanned', len(allidx), '(m=7:', e57_m7, ') invariant hits with new classes', len(e57hits), flush=True)
    # explicit unitary search on hits
    for h in hits:
        f, spec = cfgs[h['name']]
        B = dedup_bases([[np.array([complex(*z) for z in v]) for v in X] for X in spec])
        h['unitary_equiv'] = [ci for ci in h['classes'] if unitary_search(num[cls[ci]['rep']], B) is not None]
    for h in e57hits:
        al = dedup_bases([[LS.RAYS[i] for i in LS.BASES[b]] for b in h['idx']])
        h['unitary_equiv'] = [ci for ci in h['classes'] if unitary_search(num[cls[ci]['rep']], al) is not None]
    out['new_vs_round1'] = {'families_cfgs_scanned': len(cfgs), 'families_m_hist': m_hist, 'families_hits': hits,
                            'e57_seven_scanned': len(allidx), 'e57_seven_m7': e57_m7, 'e57_hits': e57hits,
                            'reps7_info': {k: v for k, v in reps7.items() if k != 'reps'}}
    # cross check: does any OLD-class invariant coincide with a NEW-class invariant? (should not)
    out['old_new_inv_overlap'] = [k for k in new_inv if k in old_inv]
    json.dump(out, open(os.path.join(HERE, 'stage2.json'), 'w'), indent=1, default=str)
    print('done %.1fs' % (time.time() - t0))


if __name__ == '__main__':
    main()
