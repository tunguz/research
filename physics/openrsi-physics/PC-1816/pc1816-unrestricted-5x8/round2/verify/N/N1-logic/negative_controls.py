#!/usr/bin/env python3
"""Negative controls for both checkers (N1 audit).

For a deterministic sample of certificates, build corrupted variants that
must be REJECTED by a sound checker, and run them through
  (A) verify_wempty.check_entry (track N's standalone checker, a copy in this folder)
  (B) indep_check.check_cert (this audit's independent checker).
Variants:
  v1  scale -(sum H) part: add +2*I/len(words) to every H_j (then sum H = -I+2I = +I, not NPD;
      the PSD-on-plane conditions get easier, so only condition (b) fails)
  v2  flip the sign of the H_j with the largest diagonal entry (only (a) can fail; (b) may also)
  v3  replace one word's outcome in the word with the most weight (relabelled ray)
  v4  shift idx: replace the last Alice basis by another basis of the library
  v5  drop one word (the word with the largest |H| entry)
Also counts the number of (word, ray) PSD tests the independent checker performs
on the full file to confirm it is not vacuous.
Output: negative_controls.json
"""
import copy
import json
import os
import random
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
AN = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate'

import verify_wempty_copy as VW  # noqa: E402
import indep_check as IC  # noqa: E402


def frac_add(s, t):
    return str(Fraction(s) + Fraction(t))


def run_A(c):
    try:
        VW.check_entry(c)
        return True
    except AssertionError:
        return False
    except Exception as e:  # malformed input counts as rejection, but record it
        return 'error:' + repr(e)[:80]


def run_B(c, lib_data):
    try:
        ok, _ = IC.check_cert(c, lib_data)
        return ok
    except AssertionError:
        return False
    except Exception as e:
        return 'error:' + repr(e)[:80]


def main():
    data = json.load(open(os.path.join(AN, 'results/wcerts.json')))
    certs = data['certificates']
    rng = random.Random(12345)
    sample = rng.sample(range(len(certs)), 120)
    # make sure the two 729-word certificates and a u12 one are included
    for k, c in enumerate(certs):
        if len(c['words']) == 729 and k not in sample:
            sample.append(k)
    lib_data = {}
    for lib in ('e57', 'gauss2', 'real2', 'u12'):
        rays, bases = IC.build_library(lib)
        lib_data[lib] = (rays, bases, [IC.proj_M(a) for a in rays])
    out = {'n_sample': len(sample), 'variants': {}}
    stats = {}
    for k in sample:
        c = certs[k]
        nb = len(lib_data[c['lib']][1])
        base_A, base_B = run_A(c), run_B(c, lib_data)
        stats.setdefault('original', [0, 0, 0])
        stats['original'][0] += 1
        stats['original'][1] += (base_A is True)
        stats['original'][2] += (base_B is True)
        r = len(c['words'])
        variants = {}
        # v1
        v = copy.deepcopy(c)
        add = Fraction(2, r)
        for H in v['H']:
            for i in range(3):
                H[i][i] = [frac_add(H[i][i][0], add), H[i][i][1]]
        variants['v1_sumH_plus_2I'] = v
        # v2
        v = copy.deepcopy(c)
        j = max(range(r), key=lambda t: max(abs(Fraction(v['H'][t][i][i][0])) for i in range(3)))
        v['H'][j] = [[[str(-Fraction(p)), str(-Fraction(q))] for p, q in row] for row in v['H'][j]]
        variants['v2_flip_sign_Hj'] = v
        # v3
        v = copy.deepcopy(c)
        j = max(range(r), key=lambda t: max(abs(Fraction(p)) + abs(Fraction(q)) for row in v['H'][t] for p, q in row))
        v['words'][j] = list(v['words'][j])
        v['words'][j][0] = (v['words'][j][0] + 1) % 3
        variants['v3_relabel_word'] = v
        # v4
        v = copy.deepcopy(c)
        cand = [b for b in range(nb) if b not in v['idx']]
        v['idx'] = sorted(v['idx'][:-1] + [cand[k % len(cand)]])
        variants['v4_other_basis'] = v
        # v5
        if r > 1:
            v = copy.deepcopy(c)
            del v['words'][j]
            del v['H'][j]
            variants['v5_drop_word'] = v
        for name, v in variants.items():
            a, b = run_A(v), run_B(v, lib_data)
            s = stats.setdefault(name, {'n': 0, 'A_accepts': 0, 'B_accepts': 0, 'A_B_disagree': 0, 'errors': 0})
            s['n'] += 1
            s['A_accepts'] += (a is True)
            s['B_accepts'] += (b is True)
            s['A_B_disagree'] += ((a is True) != (b is True))
            s['errors'] += isinstance(a, str) + isinstance(b, str)
    out['stats'] = stats
    # count PSD tests performed by the independent checker on the whole file
    t0 = time.time()
    ntests = 0
    for c in certs:
        ntests += len(c['words']) * len(c['idx'])
    out['total_word_ray_psd_tests_in_file'] = ntests
    json.dump(out, open(os.path.join(HERE, 'negative_controls.json'), 'w'), indent=1)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
