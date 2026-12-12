#!/usr/bin/env python3
"""Audit of core_table.json for claim C2 (read-only on the track's files)."""
import json, os, sys
import numpy as np
CORES = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/state/cores'
R = os.path.join(CORES, 'results')
T = json.load(open(os.path.join(CORES, 'core_table.json')))['cores']
print('n cores', len(T))
g23 = np.array([r['g2/g3'] for r in T]); print('g2/g3 range', g23.min(), g23.max())
print('any inside archived box:', any(r['minimizer_inside_archived_box'] for r in T))
for shape in ('4x11', '5x8'):
    rs = [r for r in T if r['source'] == shape]
    act = {}
    for r in rs:
        key = '+'.join(x for x in r['active_at_minimizer'] if x in ('triangle', '2m')) or 'none'
        act[key] = act.get(key, 0) + 1
    print(shape, act)
# where location fields and minimum come from different runs
print('\nCores whose reported minimum came from a run other than the region LM (location fields then from region LM unless fixed-state scan):')
ex = {'4x11': json.load(open(os.path.join(R, 'P4B11_extra_table.json'))), '5x8': json.load(open(os.path.join(R, 'B8_extra_table.json')))}
for r in T:
    if r['min_found_by'] != 'region LM (200 starts + polish)':
        s = r['amplitudes_s1_1']
        line = f"{r['source']} core {r['index']}: min {r['min_residual2_over_region']:.3e} by '{r['min_found_by']}', regionLM {r['min_residual2_region_LM']:.3e}; reported loc s=(1,{s[1]:.6f},{s[2]:.6f}) active={r['active_at_minimizer']}"
        e = ex[r['source']].get(str(r['index']))
        if e:
            b = e['best']
            line += f"\n      extra-run best {e['best_residual2']:.3e} at s=(1,{b['amplitudes_s1_1'][1]:.6f},{b['amplitudes_s1_1'][2]:.6f}) active={b['active']}"
        print(line)
# polished endpoints: are all endpoints on the 2m edge? spread of states
print('\nPolished endpoint location spread (per core: number of polished endpoints NOT on the 2m edge, and their residuals):')
cnt = 0
for r in T:
    h = 1 / (2 * r['m'])
    off = [(p['residual2'], p['amplitudes_s1_1'][1], p['amplitudes_s1_1'][2], p['active']) for p in r['polished_endpoints'] if '2m' not in p['active']]
    if off:
        cnt += 1
        best_off = min(off)
        print(f"  {r['source']} core {r['index']}: min {r['min_residual2_over_region']:.2e}; off-edge endpoints {len(off)}/{len(r['polished_endpoints'])}, best off-edge {best_off[0]:.2e} at s=(1,{best_off[1]:.4f},{best_off[2]:.4f}) {best_off[3]}")
print('cores with some polished endpoint off the 2m edge:', cnt)
# core 83 details
r83 = [r for r in T if r['source'] == '5x8' and r['index'] == 83][0]
print('\ncore 83:', {k: r83[k] for k in ('min_residual2_over_region', 'min_found_by', 'active_at_minimizer', 'amplitudes_s1_1', 'triangle_slack', 'bound_slack_2m', 'g2/g3')})
for p in r83['polished_endpoints']:
    print('   endpoint', p)
