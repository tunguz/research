#!/usr/bin/env python3
"""C7 coverage audit, part 1: independent check of the orbit enumeration of
7-subsets of the 22 E57 bases.
 (a) rebuild the symmetry group independently (monomial (anti)unitaries with
     6th-root phases), check each element maps the ray set onto itself and
     preserves |<r_i|r_j>| exactly (so it is a genuine symmetry),
 (b) Burnside count of orbits of 7-subsets,
 (c) canonical form (lex-min image) of every one of the C(22,7) subsets; check
     the set of canonical forms equals the archived 644 reps, and orbit sizes
     sum to C(22,7),
 (d) map archived JSONL records to reps; check done set and orbit sizes."""
import itertools, json, os, sys, math
import numpy as np
from collections import Counter

SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
SEARCH = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/search'
sys.path.insert(0, SEARCH)
import library_sweep as LS

def main():
    LS.init('e57')
    R = np.array(LS.RAYS); B = LS.BASES
    print('rays', len(R), 'bases', len(B))
    # independent ray lookup via Gram-type invariant: ray identity by |<u|v>|=1
    def find(v):
        ov = np.abs(R.conj() @ v)
        j = np.where(np.abs(ov - 1) < 1e-9)[0]
        return int(j[0]) if len(j) == 1 else None
    z = np.exp(2j*np.pi/6)
    gram = np.abs(R.conj() @ R.T)
    bset = {tuple(sorted(b)): j for j, b in enumerate(B)}
    perms = set(); nelem = 0
    for P in itertools.permutations(range(3)):
        for a in range(6):
            for b in range(6):
                for cj in (0, 1):
                    D = np.array([1, z**a, z**b])
                    imgs = []
                    ok = True
                    for v in R:
                        w = np.conj(v) if cj else v
                        u = D * w[list(P)]
                        j = find(u)
                        if j is None: ok = False; break
                        imgs.append(j)
                    if not ok: continue
                    nelem += 1
                    imgs = np.array(imgs)
                    assert np.allclose(gram[np.ix_(imgs, imgs)], gram, atol=1e-12)
                    bp = tuple(bset[tuple(sorted(imgs[list(bb)]))] for bb in B)
                    perms.add(bp)
    perms = np.array(sorted(perms), dtype=np.int64)
    print('group elements mapping rays to rays', nelem, 'distinct base perms', len(perms))
    # Burnside
    def fixcount(p, k):
        # number of k-subsets fixed by permutation p = coefficient of t^k in prod over cycles (1+t^len)
        seen = [False]*len(p); lens = []
        for i in range(len(p)):
            if not seen[i]:
                L = 0; j = i
                while not seen[j]:
                    seen[j] = True; j = p[j]; L += 1
                lens.append(L)
        poly = [1] + [0]*k
        for L in lens:
            new = poly[:]
            for d in range(k+1-L):
                new[d+L] += poly[d]
            poly = new
        return poly[k]
    tot = sum(fixcount(list(p), 7) for p in perms)
    assert tot % len(perms) == 0
    print('Burnside orbits of 7-subsets:', tot // len(perms), '(C(22,7)=%d)' % math.comb(22, 7))
    # canonical forms of all subsets
    combos = np.array(list(itertools.combinations(range(22), 7)), dtype=np.int64)
    # encode a sorted 7-tuple as a base-22 integer preserving lex order
    w = 22 ** np.arange(6, -1, -1, dtype=np.int64)
    canon = np.full(len(combos), np.iinfo(np.int64).max, dtype=np.int64)
    for p in perms:
        img = np.sort(p[combos], axis=1)
        code = img @ w
        canon = np.minimum(canon, code)
    own = combos @ w
    reps_canon = set(np.unique(canon).tolist())
    print('distinct canonical forms', len(reps_canon))
    arch = json.load(open(os.path.join(SURV, 'results', 'e57_seven_reps.json')))
    arch_codes = set(int(np.array(r) @ w) for r in arch['reps'])
    print('archived reps', len(arch['reps']), 'group', arch['group'],
          'archived == recomputed canonical set:', arch_codes == reps_canon)
    sizes = Counter(canon.tolist())
    print('orbit sizes sum', sum(sizes.values()))
    recs = [json.loads(l) for l in open(os.path.join(SURV, 'results', 'e57_seven.jsonl'))]
    done_codes = [int(np.array(r['idx']) @ w) for r in recs]
    print('records', len(recs), 'distinct', len(set(done_codes)), 'all canonical reps:', all(c in reps_canon for c in done_codes))
    done_subsets = sum(sizes[c] for c in set(done_codes))
    print('7-subsets covered by the evaluated orbits: %d of %d (%.1f%%)' % (done_subsets, len(combos), 100*done_subsets/len(combos)))
    # how many reps start with 0,1 etc
    rep_list = sorted(arch['reps'])
    done_set = set(tuple(r['idx']) for r in recs)
    print('first-two-bases histogram of evaluated reps', Counter(tuple(r[:2]) for r in done_set))
    print('first-two-bases histogram of all reps', Counter(tuple(r[:2]) for r in rep_list))
    print('last evaluated rep (lex)', max(done_set), ' first unevaluated', min(set(map(tuple, rep_list)) - done_set))
    out = {'group_elements': nelem, 'distinct_base_perms': int(len(perms)), 'burnside_orbits': tot // len(perms),
           'canonical_forms': len(reps_canon), 'archived_reps_match': arch_codes == reps_canon,
           'records': len(recs), 'distinct_records': len(set(done_codes)),
           'subsets_covered': int(done_subsets), 'subsets_total': int(len(combos))}
    json.dump(out, open('orbit_check.json', 'w'), indent=1)

if __name__ == '__main__':
    main()
