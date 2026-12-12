#!/usr/bin/env python3
"""C6 positive control: run the track's own point-bound routine (cgpt.run_point,
independent-set bound only, exactly as run_points2 does at I/3) on configurations
with KNOWN covers at G = I:
  * F1/F2's all-six seven-basis configuration mubF6_s6:000|001|002|003|004|005
    (round one: explicit 7-setting cover at G = I, fractional cover exactly 7);
  * Cabello's configuration mubF6_s4:000|003|012|015 (9 settings at G = I).
A correct lower-bound routine must return indep_lb <= 7 and <= 9 respectively.
Also checks, at the flagged point, that no column of the track's integer covers
(POVM-feasible word sets found by column generation) contains two words of any
of the pairwise-incompatible sets reported there (consistency of the 'feasible'
and 'infeasible' verdicts of two different computations).
"""
import json
import os
import sys
import time
import warnings

import numpy as np

warnings.filterwarnings('ignore')
FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(FAM, 'lib'))
sys.path.insert(0, FAM)


def main():
    import fam_common as FC
    import run_eval as RE
    import cgpt
    specs = {}
    for f in ('cfg_mubF6.json', 'cfg_mubF12_s3.json'):
        for c in json.load(open(os.path.join(FAM, 'data', f))):
            specs[c['name']] = c['alice']
    out = {'run_point_at_I': [], 'flag_cover_consistency': []}
    for nm, known in (('mubF6_s6:000|001|002|003|004|005', 7), ('mubF6_s4:000|003|012|015', 9)):
        al = FC.distinct_bases(RE.to_alice(specs[nm]))
        C = FC.Config(al)
        t0 = time.time()
        for seed in (0, 1):
            r = cgpt.run_point(C, np.eye(3) / 3, minutes=1.0, seed=seed, indep_tries=40, indep_tmax=10.0,
                               skip_cg_above=-1)
            rec = {'name': nm, 'seed': seed, 'known_cover_at_I': known, 'indep_lb': r.get('indep_lb'),
                   'unexcludable_at_G': r.get('unexcludable_at_G'), 'tries': r.get('indep_tries'),
                   'consistent': (r.get('indep_lb') is not None and r['indep_lb'] <= known),
                   'time': round(time.time() - t0, 1)}
            out['run_point_at_I'].append(rec)
            print(rec, flush=True)
            json.dump(out, open(os.path.join(OUT, 'posctrl.json'), 'w'), indent=1)
    # flagged point: integer-cover columns vs incompatible sets
    sets = {}
    for f in ('flag_mubF6_s6_000-001-002-004-010-011_D210_t0.10.json',
              'flag_mubF6_s6_000-001-002-004-010-011_D210_t0.10_seedI.json',
              'flag_indep_mubF6_s6_000-001-002-004-010-011_D210_t0.10_s7.json'):
        d = json.load(open(os.path.join(FAM, 'data', f)))
        sets[f] = d['indep_set']
    for line in open(os.path.join(FAM, 'data', 'points2_near.jsonl')):
        r = json.loads(line)
        if r['name'] == 'mubF6_s6:000|001|002|004|010|011' and r['point'] == 'D210_t0.10':
            sets['points2_near.jsonl'] = r['indep_set']
    for f in ('flag_mubF6_s6_000-001-002-004-010-011_D210_t0.10.json',
              'flag_mubF6_s6_000-001-002-004-010-011_D210_t0.10_seedI.json'):
        d = json.load(open(os.path.join(FAM, 'data', f)))
        cols = [int(h, 16) for h in d['int_cover_hex']]
        nb = 3 ** 7
        union = 0
        for c in cols:
            union |= c
        covers_all = union == (1 << nb) - 1
        worst = 0
        for sname, S in sets.items():
            for c in cols:
                k = sum(1 for w in S if (c >> w) & 1)
                worst = max(worst, k)
        rec = {'cover_file': f, 'n_columns': len(cols), 'covers_all_words': covers_all,
               'max_words_of_any_incompatible_set_in_one_column': worst,
               'consistent': worst <= 1}
        out['flag_cover_consistency'].append(rec)
        print(rec, flush=True)
    json.dump(out, open(os.path.join(OUT, 'posctrl.json'), 'w'), indent=1)


if __name__ == '__main__':
    os.environ.setdefault('OMP_NUM_THREADS', '1')
    os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
    os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
    main()
