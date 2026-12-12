#!/usr/bin/env python3
"""Negative controls for indep_W.py: mutate cert_W.json data in memory and
check that the independent checker rejects each mutation (and that the two
track verifiers' Part II reject them too)."""
import copy
import io
import json
import os
import sys
import contextlib

OUT = os.path.dirname(os.path.abspath(__file__))
E1 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
sys.path.insert(0, OUT)
sys.path.insert(1, E1)
import indep_W  # noqa: E402
import verify_e1  # noqa: E402
import verify_e1_alt  # noqa: E402

base = json.load(open(os.path.join(E1, 'cert_W.json')))


def run_indep(d):
    orig = indep_W.json.load
    try:
        indep_W.json.load = lambda f: copy.deepcopy(d)
        with contextlib.redirect_stdout(io.StringIO()):
            indep_W.main.__globals__['OUT'] = '/private/tmp/claude-501/s/047177606681/scratchpad'
            indep_W.main()
        return True
    except AssertionError:
        return False
    finally:
        indep_W.json.load = orig


def run_v(fn, d):
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            fn(copy.deepcopy(d))
        return True
    except (AssertionError, StopIteration):
        return False


muts = {}
d = copy.deepcopy(base); d['tight'][0]['H'][3] = 3                     # x01 sign flip on word 0
muts['flip_x01_word0'] = d
d = copy.deepcopy(base); d['tight'][0]['word'][5] = 1                  # different word
muts['change_word0_last_entry'] = d
d = copy.deepcopy(base); d['tight'][6]['c'] = '1'                      # break sum
muts['weight_2_to_1'] = d
d = copy.deepcopy(base); d['tight'][0]['H'][0] = -1; d['tight'][0]['H'][2] = 3  # trace-preserving diag tweak
muts['diag_tweak_word0'] = d
d = copy.deepcopy(base); d['tight'][0]['H'][2] = 5                     # trace nonzero
muts['trace_nonzero'] = d
d = copy.deepcopy(base); d['tight'] = d['tight'][:17]                  # drop one dual
muts['drop_last_dual'] = d
d = copy.deepcopy(base); d['tight'][0]['H'][4] = -1; d['tight'][1]['H'][4] = 1  # swap y01 between w0 and w1 (sum preserved)
muts['swap_y01_w0_w1'] = d
d = copy.deepcopy(base); d['bases'][4] = [[0, 1, 0], [0, 3, 2], [0, 5, 4]]   # replace basis 4 by another orthonormal basis
muts['replace_basis4'] = d

res = {}
for k, dd in muts.items():
    r = {'indep_accepts': run_indep(dd), 'verify_e1_partII_accepts': run_v(verify_e1.part_II, dd),
         'verify_e1_alt_part2_accepts': run_v(verify_e1_alt.part2, dd)}
    res[k] = r
    print(k, r)
res['unmutated'] = {'indep_accepts': run_indep(base), 'verify_e1_partII_accepts': run_v(verify_e1.part_II, base),
                    'verify_e1_alt_part2_accepts': run_v(verify_e1_alt.part2, base)}
print('unmutated', res['unmutated'])
json.dump(res, open(os.path.join(OUT, 'indep_W_mutations.json'), 'w'), indent=1)
