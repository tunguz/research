#!/usr/bin/env python3
"""Z6 stress check, stage 3.

 1. Known positives / negatives for the own unitary search on round-one configurations:
    eis3_0:S5 ~ mubF6_s4:000|003|012|015 (Cabello twice), mubF12_s3:000|004|008 ~ mubF6_s3:000|002|004
    (4 MUBs), eis3_0:Z6c_02_o3 ~ 4 MUBs; negative: eis3_0:S5 vs the real analogue / other S5.
 2. Every JSON file under attack/ and round2/ (except this folder) that holds Alice configurations
    ('alice' lists): configurations with 7 distinct bases are compared with the 94 new classes
    (pair-overlap invariant, then own unitary search on ties).
 3. Order-3 Z6c configurations vs exact Z3c rebuilds (identity of base sets), and the seeds of the
    degenerate order-6 classes.
Writes stage3.json.
"""
import glob
import itertools
import json
import os
import pickle
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import qex as Q  # noqa: E402
import stage1 as S1  # noqa: E402
import stage2 as S2  # noqa: E402

ROOT = S1.ROOT


def spec_to_al(spec):
    return S2.dedup_bases([[np.array([complex(*z) for z in v]) for v in X] for X in spec])


def main():
    t0 = time.time()
    out = {}
    ex = pickle.load(open(os.path.join(HERE, 'z6c_exact.pkl'), 'rb'))
    cls = json.load(open(os.path.join(S1.PC, 'data', 'z6c_classes.json')))
    num = {nm: [[Q.to_np(r) for r in B] for B in d['al']] for nm, d in ex.items()}
    cfgs = {}
    for f in sorted(glob.glob(os.path.join(S1.FAM, 'data', 'cfg_*.json'))):
        for c in json.load(open(f)):
            cfgs.setdefault(c['name'], c['alice'])

    def al(n):
        if n in num:
            return num[n]
        return spec_to_al(cfgs[n])

    pos = [('eis3_0:S5', 'mubF6_s4:000|003|012|015'), ('mubF12_s3:000|004|008', 'mubF6_s3:000|002|004'),
           ('eis3_0:Z6c_02_o3', 'mubF6_s3:000|002|004'), ('eis3_0:Z6c_01_o6', 'mubF6_s6:000|001|002|003|004|005')]
    neg = [('eis3_0:S5', 'eis7_3:S5'), ('mubF6_s6:000|001|002|003|004|005', 'mubF6_s6:000|001|002|003|004|010'),
           ('eis21_24:Z6c_13_o6', 'eis21_23:Z6c_13_o6')]
    ctl = []
    for a, b in pos + neg:
        try:
            A, B = al(a), al(b)
            if not any(S2.same_ray(v, np.eye(3)[0]) for X in A for v in X):
                A, B = B, A
            r = S2.unitary_search(A, B)
            ctl.append({'pair': [a, b], 'expected': (a, b) in pos, 'found': r is not None, 'm': [len(A), len(B)]})
        except KeyError as e:
            ctl.append({'pair': [a, b], 'missing': str(e)})
    out['controls'] = ctl
    print('controls', ctl, '%.1fs' % (time.time() - t0), flush=True)

    # 2. all JSON configuration files
    exinv = {c['rep']: S1.invariants([frozenset(B) for B in ex[c['rep']]['al']]) for c in cls}
    newc = [c for c in cls if not c['evaluated_monomial_equiv'] and not c['evaluated_unitary_equiv']]
    new_inv = {}
    for c in newc:
        new_inv.setdefault(S2.exinv_rounded(exinv[c['rep']]), []).append(c['class'])
    files = sorted(set(glob.glob(os.path.join(ROOT, 'attack', '**', '*.json'), recursive=True) +
                       glob.glob(os.path.join(ROOT, 'round2', '**', '*.json'), recursive=True) +
                       glob.glob(os.path.join(ROOT, 'search', '**', '*.json'), recursive=True) +
                       glob.glob(os.path.join(ROOT, 'followup', '**', '*.json'), recursive=True) +
                       glob.glob(os.path.join(ROOT, 'nonmax', '**', '*.json'), recursive=True)))
    files = [f for f in files if HERE not in f and os.path.getsize(f) < 60_000_000]
    scanned = 0
    m7 = 0
    hits = []
    nfiles = 0
    for f in files:
        try:
            d = json.load(open(f))
        except Exception:
            continue
        items = []
        if isinstance(d, list):
            items = [x for x in d if isinstance(x, dict) and 'alice' in x]
        elif isinstance(d, dict):
            if 'alice' in d:
                items = [d]
            else:
                for v in d.values():
                    if isinstance(v, list):
                        items += [x for x in v if isinstance(x, dict) and 'alice' in x]
        if not items:
            continue
        nfiles += 1
        for x in items:
            nm = x.get('name', '?')
            if ':Z6c_' in str(nm):
                continue
            try:
                A = spec_to_al(x['alice'])
            except Exception:
                continue
            scanned += 1
            if len(A) != 7:
                continue
            m7 += 1
            k = S2.finv(A)
            if k in new_inv:
                eq = [ci for ci in new_inv[k] if S2.unitary_search(num[cls[ci]['rep']], A) is not None]
                hits.append({'file': os.path.relpath(f, ROOT), 'name': nm, 'classes': new_inv[k], 'unitary_equiv': eq})
    out['json_scan'] = {'files_with_configs': nfiles, 'configs_scanned': scanned, 'm7': m7, 'hits': hits}
    print('json scan', out['json_scan'], '%.1fs' % (time.time() - t0), flush=True)

    # 3. order-3 copies == Z3c (exact identity), degenerate order-6 seeds
    seeds = json.load(open(os.path.join(S1.FAM, 'data', 'seeds_eis21.json')))
    cols = [S1.seed_rays(s) for s in seeds]
    z3 = {}
    for si, s in enumerate(seeds):
        tag = '%s%d_%d' % (s['family'], s['k'], si)
        seen = set()
        for a in range(3):
            for b in range(3):
                el = frozenset(((k * a) % 3, (k * b) % 3) for k in range(3))
                if len(el) < 3 or el in seen:
                    continue
                seen.add(el)
                bases = [frozenset(S1.STD)]
                for e1, e2 in sorted(el):
                    d = (Q.ONE, Q.zpow(2 * e1), Q.zpow(2 * e2))
                    bases.append(frozenset(Q.canon_ray(Q.apply_diag(d, c)) for c in cols[si]))
                z3[tag + ':Z3c_%d%d_o3' % (a, b)] = set(bases)
    o3 = [n for n in ex if n.endswith('_o3')]
    ident = 0
    noident = []
    for n in o3:
        tag = n.split(':')[0]
        A = set(frozenset(B) for B in ex[n]['al'])
        if any(v == A for k, v in z3.items() if k.startswith(tag + ':')):
            ident += 1
        else:
            noident.append(n)
    # float check: my exact Z3c rebuild == stored Z3c of cfg_eis
    z3_float_ok = 0
    for k, v in z3.items():
        if k in cfgs:
            st = set(frozenset(Q.ray_from_complex(np.array([complex(*z) for z in vv])) for vv in X) for X in cfgs[k])
            z3_float_ok += (st == v)
    zero_seeds = [si for si, s in enumerate(seeds) if any(abs(complex(*z)) < 1e-9 for row in s['matrix'] for z in row)]
    deg6 = []
    for c in cls:
        if c['order'] == 6 and ex[c['rep']]['m'] < 7:
            deg6.append({'class': c['class'], 'rep': c['rep'], 'seed': c['seed'], 'm': ex[c['rep']]['m'],
                         'seed_has_zero': c['seed'] in zero_seeds,
                         'equiv': [e['name'] for e in c['evaluated_monomial_equiv'] + c['evaluated_unitary_equiv']]})
    new_from_zero_seeds = [(c['class'], c['rep']) for c in newc if c['seed'] in zero_seeds]
    out['order3'] = {'n': len(o3), 'identical_to_exact_Z3c': ident, 'not_identical': noident,
                     'exact_Z3c_rebuilds_matching_stored': z3_float_ok, 'n_Z3c_rebuilt': len(z3)}
    out['degenerate_order6_classes'] = deg6
    out['zero_seeds'] = zero_seeds
    out['new_classes_from_zero_entry_seeds'] = new_from_zero_seeds
    # do new classes from zero-entry seeds share a common ray across all bases?
    common = []
    for ci, rep in new_from_zero_seeds:
        B = [set(x) for x in ex[rep]['al']]
        inter = set.intersection(*B)
        common.append({'class': ci, 'rep': rep, 'common_rays_all_bases': len(inter)})
    out['zero_seed_new_common_ray'] = common
    print('order3', out['order3'], flush=True)
    print('degenerate order-6 classes', len(deg6), 'all from zero-entry seeds:', all(d['seed_has_zero'] for d in deg6 if d['seed'] != 0),
          [(d['class'], d['seed'], d['m']) for d in deg6], flush=True)
    print('new classes from zero-entry seeds', len(new_from_zero_seeds), common[:12], flush=True)
    json.dump(out, open(os.path.join(HERE, 'stage3.json'), 'w'), indent=1, default=str)
    print('done %.1fs' % (time.time() - t0))


if __name__ == '__main__':
    main()
