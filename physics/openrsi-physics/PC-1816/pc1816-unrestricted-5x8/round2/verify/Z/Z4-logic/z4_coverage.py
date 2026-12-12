#!/usr/bin/env python3
"""Coverage audit for claim Z4 ("every new class with all words excludable at
G = I needs > 6 Bob settings there").  Exact, standard library only (reuses
the Q(w) arithmetic of z4_check.py in this folder, not track Z's code).

  1. all 400 Z6c names of cfg_eis.json appear exactly once in z6c_classes.json;
  2. every class has either a dead_cXXX.json cert (word not excludable at I/3)
     or a pairsI cert, and the cert's (seed, gen) is the class representative's;
  3. every member of every class is EXACTLY monomially equivalent to its
     representative through the stored map (phases multiples of pi/3), each
     member rebuilt exactly from its own generator;
  4. every rebuilt configuration matches its stored floats in cfg_eis.json;
  5. new classes alive at I (no dead cert) are exactly the 14 pairsI classes.
"""
import glob
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from z4_check import (E, Fr, ZPOW, build, same_config_exact, same_config_float, float_distinct, cnorm,  # noqa: E402
                      PC, DATA, OUT)


def main():
    seeds = json.load(open(os.path.join(DATA, 'seeds_eis21.json')))
    cfgl = json.load(open(os.path.join(DATA, 'cfg_eis.json')))
    cfg = {c['name']: c for c in cfgl}
    z6names = [c['name'] for c in cfgl if ':Z6c_' in c['name']]
    classes = json.load(open(os.path.join(PC, 'data', 'z6c_classes.json')))
    res = {}
    allm = [m for c in classes for m in c['members']]
    res['n_z6c_in_cfg'] = len(z6names)
    res['n_z6c_distinct'] = len(set(z6names))
    res['members_cover_all_once'] = sorted(allm) == sorted(set(z6names)) and len(allm) == len(set(allm))
    # exact seed columns from any cert
    cols = {}
    certs = {}
    for f in sorted(glob.glob(os.path.join(PC, 'certs', '*.json'))):
        c = json.load(open(f))
        if 'seed_columns_Zomega' in c:
            sc = [[E(Fr(p), Fr(q)) for p, q in col] for col in c['seed_columns_Zomega']]
            if c['seed'] in cols:
                # consistency across certs: same rays
                from z4_check import parallel
                assert all(any(parallel(u, v) for v in cols[c['seed']]) for u in sc)
            else:
                cols[c['seed']] = sc
        certs[os.path.basename(f)] = c
    res['seeds_with_exact_columns'] = sorted(cols)
    # float check of seed columns
    seed_ok = {}
    for si, sc in cols.items():
        O = [[complex(*z) for z in row] for row in seeds[si]['matrix']]
        ok = True
        for j in range(3):
            ce = cnorm([t.cx() for t in sc[j]])
            cf = cnorm([O[i][j] for i in range(3)])
            ok &= abs(abs(sum(x.conjugate() * y for x, y in zip(cf, ce))) - 1) < 1e-12
        seed_ok[si] = ok
    res['seed_columns_match_floats'] = all(seed_ok.values()) and len(seed_ok) == 25
    bad_maps, bad_cfg, cert_issue = [], [], []
    alive_new, alive_old = [], []
    for cl in classes:
        rep = cl['rep']
        si = cl['seed']
        a, b = cl['gen']
        R = build(cols[si], a, b)
        if len(R) != cl['m']:
            bad_maps.append([rep, 'm'])
        for mname, mp in cl['maps'].items():
            s2, v2 = mname.split(':')
            assert int(s2.split('_')[1]) == si
            g = v2.split('_')[1]
            M = build(cols[si], int(g[0]), int(g[1]))
            stored = float_distinct([[[complex(*z) for z in v] for v in B] for B in cfg[mname]['alice']])
            if not same_config_float([[cnorm([t.cx() for t in v]) for v in B] for B in M], stored):
                bad_cfg.append(mname)
            if mp == 'identity':
                ok = same_config_exact(M, R)
            else:
                P = mp['perm']
                ks = []
                for ph in mp['phases']:
                    k = ph / (math.pi / 3)
                    assert abs(k - round(k)) < 1e-9
                    ks.append(int(round(k)) % 6)

                def T(vv):
                    w = [vv[P[i]] for i in range(3)]
                    if mp['conj']:
                        w = [t.cj() for t in w]
                    return [ZPOW[ks[i]] * w[i] for i in range(3)]
                ok = same_config_exact([[T(v) for v in B] for B in R], M)
            if not ok:
                bad_maps.append([rep, mname])
        dead = certs.get('dead_c%03d.json' % cl['class'])
        pI = certs.get('pairsI_c%03d.json' % cl['class']) or (certs.get('pairsI_target.json') if rep == 'eis21_24:Z6c_13_o6' else None)
        new = not cl['evaluated_monomial_equiv'] and not cl['evaluated_unitary_equiv']
        for c in (dead, pI):
            if c is not None and (c['seed'] != si or list(c['gen']) != [a, b] or c['m'] != cl['m']):
                cert_issue.append([rep, 'seed/gen mismatch'])
        if dead is None:
            (alive_new if new else alive_old).append([cl['class'], rep, pI is not None, pI['lower_bound_settings'] if pI else None])
        if dead is not None and dead.get('class') not in (None, cl['class']):
            cert_issue.append([rep, 'dead class index mismatch'])
    res.update({'bad_maps': bad_maps, 'bad_cfg_match': bad_cfg, 'cert_issues': cert_issue,
                'alive_at_I_new': alive_new, 'alive_at_I_old': alive_old,
                'n_classes': len(classes),
                'n_new': sum(1 for c in classes if not c['evaluated_monomial_equiv'] and not c['evaluated_unitary_equiv'])})
    json.dump(res, open(os.path.join(OUT, 'z4_coverage.json'), 'w'), indent=1)
    for k, v in res.items():
        print(k, v)


if __name__ == '__main__':
    main()
