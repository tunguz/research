#!/usr/bin/env python3
"""Exact version of the E57 exclusion test for the 94 new classes: E57 bases are
rebuilt exactly over Q(omega); a new class is excluded from every E57
configuration (any unitary or antiunitary image of 7 E57 bases) if one of its
basis-pair overlap matrices (exact rationals, canonical up to row/column
permutation and transpose) never occurs between two E57 bases.
Writes e57_exact.json."""
import itertools, json, os, sys, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import qw_exact as Q
import z6_roundone_equiv as R

def main():
    rays57, bases57 = R.e57_bases()
    EB = []
    for B in bases57:
        XB = []
        for v in B:
            P, dev = Q.exact_proj_from_float(list(v), nmax=50)
            assert P is not None and dev < 1e-12
            XB.append(P)
        EB.append(XB)
    assert len(Q.distinct(EB)) == 22
    epairs = set(Q._canon_matrix([[Q.overlap(P, Qm) for Qm in Y] for P in X]) for X, Y in itertools.combinations(EB, 2))
    eover = set(Q.overlap(P, Qm) for P, Qm in itertools.combinations([P for X in EB for P in X], 2))
    track = json.load(open(R.TRACK))
    new = [c for c in track if not c['evaluated_monomial_equiv'] and not c['evaluated_unitary_equiv']]
    mine = json.load(open(os.path.join(HERE, 'classes_exact.json')))
    # exact rebuild of reps
    seeds = json.load(open(os.path.join(R.FAM, 'data', 'seeds_eis21.json')))
    seedP = []
    for s in seeds:
        M = [[complex(*z) for z in row] for row in s['matrix']]
        seedP.append([Q.exact_proj_from_float([M[i][j] for i in range(3)])[0] for j in range(3)])
    STD = [Q.std_proj(k) for k in range(3)]
    res = {}
    nexcl = 0
    nexcl_over = 0
    for c in new:
        nm = c['rep']
        sname, var = nm.split(':')
        si = int(sname.split('_')[1]); g = var.split('_')[1]; a, b = int(g[0]), int(g[1])
        H = sorted({((t * a) % 6, (t * b) % 6) for t in range(6)})
        al = [list(STD)] + [[Q.conj_diag(P, (Q.ONE, Q.qpow(Q.ZETA, e1), Q.qpow(Q.ZETA, e2))) for P in seedP[si]] for e1, e2 in H]
        al = Q.distinct(al)
        pairs = set(Q._canon_matrix([[Q.overlap(P, Qm) for Qm in Y] for P in X]) for X, Y in itertools.combinations(al, 2))
        over = set(Q.overlap(P, Qm) for X, Y in itertools.combinations(al, 2) for P in X for Qm in Y)
        miss = pairs - epairs
        omiss = over - eover
        res[nm] = {'k': c['k'], 'pairs_missing_from_E57': len(miss), 'n_pairs': len(pairs),
                   'overlap_values_missing_from_E57': sorted(str(x) for x in omiss)[:6]}
        nexcl += bool(miss)
        nexcl_over += bool(omiss)
    print('E57 exact: 22 bases; distinct E57 basis-pair matrices', len(epairs), '; overlap values', sorted(str(x) for x in eover))
    print('new classes excluded by a basis-pair matrix: %d / %d; by an overlap value alone: %d' % (nexcl, len(new), nexcl_over))
    byk = collections.Counter((v['k'], bool(v['overlap_values_missing_from_E57'])) for v in res.values())
    print('by seed k (k, excluded by overlap value):', sorted(byk.items()))
    json.dump({'excluded_by_pair_matrix': nexcl, 'excluded_by_overlap_value': nexcl_over, 'n_new': len(new), 'detail': res},
              open(os.path.join(HERE, 'e57_exact.json'), 'w'), indent=1)

if __name__ == '__main__':
    main()
