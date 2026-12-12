#!/usr/bin/env python3
"""Round 6 updated slot-based cube-and-conquer CEGAR for projective 5x8 and 6x7 at |Phi_3>,
pre-seeded with ALL 65 Round 4 pure cores + 3 Round 5 pure cores + 12 Round 6 `distinct_sos`
cores (= 80 exact verified C^3 obstructions!), AND including the exact `d=1, R=18` gap slice
noted in Round 5 (`5x8_d1_R18_27`, `6x7_d1_R18_27`, plus exact packing-sharpened `d=0, R>=21`
and `d=1, R>=20` bands!).

Note: Every sampled graph in slot-based CEGAR represents quotiented DISTINCT rays (equal rays
merged via union-find on E), so injective subgraph embeddings of `distinct_sos` certificates
are 100% sound!
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_v, '1')

import argparse
import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'round5' / 'proj13'))
sys.path.insert(0, str(ROOT / 'round4' / 'proj13'))
import cegar_proj13 as CG
import cube_cegar_r5 as CC5


def load_combined_80_cores():
    lib = []
    counts = {'r4': 0, 'r5': 0, 'r6_dsos': 0}
    for tag, cdir in [
        ('r4', ROOT / 'round4' / 'proj13' / 'certs'),
        ('r5', ROOT / 'round5' / 'proj13' / 'certs'),
        ('r6_dsos', HERE / 'certs'),
    ]:
        for p in sorted(cdir.glob('*.json')):
            d = json.loads(p.read_text())
            cc = CG.CompiledCore(p.stem, d['R'], d['edges'], method=d['method'])
            lib.append(cc)
            counts[tag] += 1
    lib.sort(key=lambda c: (c.R, len(c.edges)))
    return lib, counts


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('shape', choices=['5x8', '6x7'])
    ap.add_argument('--budget', type=float, default=18.0)
    args = ap.parse_args()

    res_dir = HERE / 'results'
    res_dir.mkdir(parents=True, exist_ok=True)
    lib, lib_counts = load_combined_80_cores()
    print(f"Loaded {len(lib)} pre-seeded exact C^3 cores: {lib_counts}", flush=True)
    save_dir = Path(f'/tmp/proj13_r6_cc_{args.shape}')

    t0 = time.time()
    if args.shape == '5x8':
        cubes = [
            # Explicitly cover R=18..19 d=1 (also proved UNSAT directly via onb_k12_R19 LRAT!)
            ('5x8_d1_R18_27',       dict(sym_prefix=16, min_shared_ab_eq=2, exact_ab_id=1, min_rays=18, max_rays=27)),
            ('5x8_d1_R20_29',       dict(sym_prefix=16, min_shared_ab_eq=2, exact_ab_id=1, min_rays=20, max_rays=29)),
            ('5x8_d1_R30_36',       dict(sym_prefix=16, min_shared_ab_eq=2, exact_ab_id=1, min_rays=30, max_rays=36)),
            # d=0 sharpened to R >= 21 (R <= 20 proved UNSAT via onb_k13_R20 LRAT!)
            ('5x8_d0_aa0_R21_29',   dict(sym_prefix=16, min_shared_ab_eq=2, exact_ab_id=0, exact_aa_sh=0, min_rays=21, max_rays=29)),
            ('5x8_d0_aa0_R30_34',   dict(sym_prefix=16, min_shared_ab_eq=2, exact_ab_id=0, exact_aa_sh=0, min_rays=30, max_rays=34)),
            ('5x8_d0_aa0_R35_37',   dict(sym_prefix=16, min_shared_ab_eq=2, exact_ab_id=0, exact_aa_sh=0, min_rays=35, max_rays=37)),
            ('5x8_d0_aage1_R21_29', dict(sym_prefix=16, min_shared_ab_eq=2, exact_ab_id=0, min_aa_sh=1, min_rays=21, max_rays=29)),
            ('5x8_d0_aage1_R30_37', dict(sym_prefix=16, min_shared_ab_eq=2, exact_ab_id=0, min_aa_sh=1, min_rays=30, max_rays=37)),
            ('5x8_dge2_R18_26',     dict(sym_prefix=16, min_shared_ab_eq=2, min_ab_id=2, min_rays=18, max_rays=26)),
            ('5x8_dge2_R27_33',     dict(sym_prefix=16, min_shared_ab_eq=2, min_ab_id=2, min_rays=27, max_rays=33)),
        ]
        rows = [CC5.run_cube(5, 8, tg, kw, lib, time_limit=args.budget, save_dir=save_dir) for tg, kw in cubes]
    else:
        cubes = [
            ('6x7_ab0_R21_39',      dict(sym_prefix=16, force_shared_ab=False, max_ab_eq=0, min_rays=21, max_rays=39)),
            ('6x7_d1_R18_27',       dict(sym_prefix=16, force_shared_ab=True, exact_ab_id=1, min_rays=18, max_rays=27)),
            ('6x7_d1_R20_29',       dict(sym_prefix=16, force_shared_ab=True, exact_ab_id=1, min_rays=20, max_rays=29)),
            ('6x7_d1_R30_36',       dict(sym_prefix=16, force_shared_ab=True, exact_ab_id=1, min_rays=30, max_rays=36)),
            ('6x7_d0_aa0_R21_29',   dict(sym_prefix=16, force_shared_ab=True, exact_ab_id=0, exact_aa_sh=0, min_rays=21, max_rays=29)),
            ('6x7_d0_aa0_R30_34',   dict(sym_prefix=16, force_shared_ab=True, exact_ab_id=0, exact_aa_sh=0, min_rays=30, max_rays=34)),
            ('6x7_d0_aa0_R35_38',   dict(sym_prefix=16, force_shared_ab=True, exact_ab_id=0, exact_aa_sh=0, min_rays=35, max_rays=38)),
            ('6x7_d0_aage1_R21_29', dict(sym_prefix=16, force_shared_ab=True, exact_ab_id=0, min_aa_sh=1, min_rays=21, max_rays=29)),
            ('6x7_d0_aage1_R30_38', dict(sym_prefix=16, force_shared_ab=True, exact_ab_id=0, min_aa_sh=1, min_rays=30, max_rays=38)),
            ('6x7_dge2_R18_26',     dict(sym_prefix=16, force_shared_ab=True, min_ab_id=2, min_rays=18, max_rays=26)),
            ('6x7_dge2_R27_33',     dict(sym_prefix=16, force_shared_ab=True, min_ab_id=2, min_rays=27, max_rays=33)),
        ]
        rows = [CC5.run_cube(6, 7, tg, kw, lib, time_limit=args.budget, save_dir=save_dir) for tg, kw in cubes]

    payload = {
        'shape': args.shape,
        'preseeded_cores_total': len(lib),
        'preseeded_cores_breakdown': lib_counts,
        'budget_per_cube_sec': args.budget,
        'total_elapsed_sec': round(time.time() - t0, 2),
        'cubes': rows,
    }
    out_p = res_dir / f'cube_cegar_{args.shape}_r6.json'
    out_p.write_text(json.dumps(payload, indent=2))
    print(f"DONE cegar_r6 {args.shape} -> {out_p.name} ({payload['total_elapsed_sec']}s)", flush=True)


if __name__ == '__main__':
    main()
