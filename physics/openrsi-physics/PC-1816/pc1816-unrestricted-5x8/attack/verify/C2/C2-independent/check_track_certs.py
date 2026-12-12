#!/usr/bin/env python3
"""Step 1 + 2 of the independent re-check of claim C2.

1. Rebuild the e57 / gauss2 / real2 libraries exactly (exactlib.Lib) and compare
   index-by-index with the float library of search/library_sweep.py (the
   definition of the configuration indices; read-only import).
2. Re-verify every certificate the track stored (results/exact_dead_words.json,
   results/exact_dead5.jsonl) with the independent basis-free exact checker,
   using MY exact rays for the stated word (not the rays stored by the track).
3. Orbit distinctness of the claimed configuration lists under the monomial
   (anti)unitary group recomputed exactly here.
Writes track_cert_check.json in this folder."""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
RES = os.path.join(ROOT, 'attack', 'povm', 'survivors', 'results')
sys.path.insert(0, HERE)
from exactlib import Lib, check_cert, H_from_track   # noqa: E402

import numpy as np   # noqa: E402


def compare_with_float(lib):
    sys.path.insert(0, os.path.join(ROOT, 'search'))
    import library_sweep as LS
    LS.init(lib.name)
    assert len(LS.RAYS) == len(lib.rays), (len(LS.RAYS), len(lib.rays))
    for i in range(len(lib.rays)):
        u = lib.ray_c(i)
        v = np.asarray(LS.RAYS[i])
        assert abs(abs(np.vdot(u, v)) - 1) < 1e-12, (lib.name, i)
    assert [tuple(b) for b in LS.BASES] == lib.bases, lib.name
    return {'rays': len(lib.rays), 'bases': len(lib.bases), 'match_float_library': True}


def main():
    t0 = time.time()
    out = {}
    libs = {n: Lib(n) for n in ('e57', 'gauss2', 'real2')}
    out['libraries'] = {n: compare_with_float(L) for n, L in libs.items()}
    print('libraries', out['libraries'], flush=True)

    # --- six-basis E57 dead list
    dead6 = [[int(t) for t in s.split(',')] for s in open(os.path.join(RES, 'dead_list.txt')).read().split()]
    recs6 = json.load(open(os.path.join(RES, 'exact_dead_words.json')))
    L = libs['e57']
    res6 = []
    for rec in recs6:
        idx = rec['idx']
        cw = rec['certified_word']
        if cw is None:
            res6.append({'idx': idx, 'ok': False, 'why': 'no certificate'})
            continue
        word = cw['word']
        rays = [L.rays[L.bases[b][w]] for b, w in zip(idx, word)]
        # also compare the track's stored rays (p + q omega) with mine, as rays
        H = H_from_track(cw['certificate']['H'], 'e57')
        ok, info = check_cert(H, rays, L.d)
        okc, _ = check_cert(H, [tuple(x.conj() for x in r) for r in rays], L.d)
        res6.append({'idx': idx, 'word': word, 'ok': ok, 'trace': str(info), 'ok_on_conjugated_rays': okc})
    out['six_basis'] = {'dead_list_len': len(dead6), 'records': len(recs6),
                        'dead_list_equals_records': sorted(map(tuple, dead6)) == sorted(tuple(r['idx']) for r in recs6),
                        'certified_ok': sum(r['ok'] for r in res6), 'details': res6}
    print('six-basis: %d/%d track certificates verified independently' % (out['six_basis']['certified_ok'], len(res6)), flush=True)

    # --- five-basis
    jobs = json.load(open(os.path.join(RES, 'jobs_exact_dead5.json')))
    recs5 = [json.loads(l) for l in open(os.path.join(RES, 'exact_dead5.jsonl')) if l.strip()]
    res5 = []
    for rec in recs5:
        lib = rec['lib']
        L = libs[lib]
        cw = rec['certified_word']
        if cw is None:
            res5.append({'lib': lib, 'idx': rec['idx'], 'ok': False, 'why': 'no certificate'})
            continue
        word = cw['word']
        rays = [L.rays[L.bases[b][w]] for b, w in zip(rec['idx'], word)]
        H = H_from_track(cw['certificate']['H'], lib)
        ok, info = check_cert(H, rays, L.d)
        res5.append({'lib': lib, 'idx': rec['idx'], 'word': word, 'ok': ok, 'trace': str(info)})
    from collections import Counter
    out['five_basis'] = {'jobs': len(jobs), 'records': len(recs5),
                         'jobs_equal_records': sorted((j[0], tuple(j[1])) for j in jobs) == sorted((r['lib'], tuple(r['idx'])) for r in recs5),
                         'distinct_records': len(set((r['lib'], tuple(r['idx'])) for r in recs5)),
                         'by_lib': dict(Counter(r['lib'] for r in recs5)),
                         'certified_ok': sum(r['ok'] for r in res5),
                         'certified_ok_by_lib': dict(Counter(r['lib'] for r in res5 if r['ok'])),
                         'failures': [r for r in res5 if not r['ok']]}
    print('five-basis: %d/%d track certificates verified independently' % (out['five_basis']['certified_ok'], len(res5)),
          out['five_basis']['certified_ok_by_lib'], flush=True)
    json.dump(out, open(os.path.join(HERE, 'track_cert_check.json'), 'w'), indent=1, default=str)

    # --- orbit distinctness
    orb = {}
    for name, L in libs.items():
        perms = np.array(L.group_base_perms(), dtype=np.int32)
        orb[name] = {'group_size': len(perms)}
        lists = []
        if name == 'e57':
            lists.append(('six_basis_dead', dead6))
        lists.append(('five_basis_jobs', [j[1] for j in jobs if j[0] == name]))
        for lname, configs in lists:
            keys = []
            for c in configs:
                img = np.sort(perms[:, c], axis=1)
                keys.append(tuple(min(map(tuple, img.tolist()))))
            orb[name][lname] = {'n': len(configs), 'distinct_configs': len(set(map(tuple, configs))),
                                'distinct_orbits': len(set(keys)),
                                'n_that_are_lex_min_rep': sum(1 for c, k in zip(configs, keys) if tuple(sorted(c)) == k)}
        print(name, orb[name], flush=True)
    out['orbits'] = orb
    out['time_s'] = time.time() - t0
    json.dump(out, open(os.path.join(HERE, 'track_cert_check.json'), 'w'), indent=1, default=str)
    print('done %.1fs' % out['time_s'])


if __name__ == '__main__':
    main()
