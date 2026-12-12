#!/usr/bin/env python3
"""Positive controls: (1) the track's iteration-0 SAT candidate (read from runs/P3B200.json) under my
own class semantics; (2) C = {} search without the core must find a cover."""
import json, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import enum_p3 as M

run = json.load(open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident/runs/P3B200.json'))
cand = run['log'][0]['cand']
E = M.pmask([(M.vtx(*u), M.vtx(*w)) for u, w in cand['E']])
part = tuple((v,) for v in range(9))
out = {}
for use_core in (False, True):
    inst = M.Instance(part, use_core=use_core)
    viol = [f for f in inst.forb if f & E == f]
    out[f'candidate_violations_use_core={use_core}'] = len(viol)
inst = M.Instance(part, use_core=False)
out['candidate_covers'] = inst.covers(E)
rm = inst.recmask(E)
out['candidate_word_reasons'] = [inst.word_excluded(rm, Wc) for Wc in inst.word_cls]
out['candidate_contains_core_image'] = [M.describe(f) for f in M.CORE_IMAGES if f & E == f]
out['core_images'] = len(M.CORE_IMAGES)
sols = inst.search(max_solutions=5)
out['C_empty_no_core_solutions'] = [{'E': M.describe(s), 'contains_core': any(f & s == f for f in M.CORE_IMAGES), 'covers': inst.covers(s)} for s in sols]
out['C_empty_no_core_nodes'] = inst.nodes
print(json.dumps(out, indent=1))
json.dump(out, open('control_candidate.json', 'w'), indent=1)
