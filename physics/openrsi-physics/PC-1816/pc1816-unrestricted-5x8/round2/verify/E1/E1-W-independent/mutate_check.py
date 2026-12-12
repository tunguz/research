#!/usr/bin/env python3
"""Sensitivity test of check_W_exact.py: mutated copies of the certificate
data must be rejected (claim flag False), except the one deliberately valid
transformation (complex-conjugating a whole membership POVM, valid because
G = I is real).  Mutated files are written under ./mut/ (this folder only)."""
import copy
import io
import json
import os
import sys
import contextlib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check_W_exact as C  # noqa: E402

SRC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
W0 = json.load(open(SRC + '/cert_W.json'))
M0 = json.load(open(SRC + '/cert_member.json'))


def run(name, W, M, expect):
    d = os.path.join(HERE, 'mut', name)
    os.makedirs(d, exist_ok=True)
    json.dump(W, open(d + '/cert_W.json', 'w'))
    json.dump(M, open(d + '/cert_member.json', 'w'))
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            r = C.main(d)
        flag = r['claim_W_equals_I3_exact']
        why = {k: r[k] for k in ('part_a_pass', 'part_b_pass', 'bases_match_library_sets')}
    except Exception as e:  # an assertion inside the checker is also a rejection
        flag, why = False, 'exception: %s %s' % (type(e).__name__, str(e)[:60])
    ok = (flag == expect)
    print('%-34s accepted=%-5s expected=%-5s %s  %s' % (name, flag, expect, 'OK ' if ok else 'BAD', why), flush=True)
    return {'name': name, 'accepted': flag, 'expected': expect, 'ok': ok, 'why': str(why)}


out = []
out.append(run('identity', copy.deepcopy(W0), copy.deepcopy(M0), True))
W = copy.deepcopy(W0); W['tight'][0]['H'][4] += 1
out.append(run('a_H0_y01_plus1', W, M0, False))
W = copy.deepcopy(W0); W['tight'][6]['c'] = '1'
out.append(run('a_weight6_2to1', W, M0, False))
W = copy.deepcopy(W0); W['tight'][0]['word'] = [0, 0, 0, 0, 0, 1]
out.append(run('a_word0_changed', W, M0, False))
W = copy.deepcopy(W0); W['tight'][3]['H'] = [-x for x in W['tight'][3]['H']]
out.append(run('a_H3_negated', W, M0, False))
W = copy.deepcopy(W0)
for t in W['tight']:
    h = t['H']; t['H'] = [h[0], h[1], h[2], h[3], -h[4], h[5], -h[6], h[7], -h[8]]  # conj all: other convention
out.append(run('a_all_H_conjugated', W, M0, True))  # valid: PSD in the conj convention, same conclusion
W = copy.deepcopy(W0); W['tight'][9]['H'] = [x * 2 for x in W['tight'][9]['H']]
out.append(run('a_H9_doubled_sum_broken', W, M0, False))
M = copy.deepcopy(M0); M['words'][0]['terms'][0][1] = '1/287'
out.append(run('b_weight_changed', W0, M, False))
M = copy.deepcopy(M0); M['words'][5]['terms'][0][0][1][0] += 1
out.append(run('b_vector_entry_changed', W0, M, False))
M = copy.deepcopy(M0); M['words'][728]['word'] = M['words'][0]['word']
out.append(run('b_word_label_duplicated', W0, M, False))
M = copy.deepcopy(M0); M['words'][100]['terms'] = M['words'][100]['terms'][:-1]
out.append(run('b_term_dropped', W0, M, False))
M = copy.deepcopy(M0); M['words'][200]['word'] = M0['words'][201]['word']; M['words'][201]['word'] = M0['words'][200]['word']
# valid: each of these two POVMs also excludes the other word (see mutate_extra.json)
out.append(run('b_labels_swapped_200_201_valid', W0, M, True))
M = copy.deepcopy(M0); M['words'][0]['word'] = M0['words'][728]['word']; M['words'][728]['word'] = M0['words'][0]['word']
out.append(run('b_labels_swapped_0_728', W0, M, False))
M = copy.deepcopy(M0)
for t in M['words'][7]['terms']:
    t[0] = [[p, -q] for p, q in t[0]]
out.append(run('b_one_POVM_conjugated_valid', W0, M, True))
W = copy.deepcopy(W0); W['bases'][5][0][2] = (W['bases'][5][0][2] + 1) % 6
M = copy.deepcopy(M0); M['bases'] = W['bases']
out.append(run('bases_exponent_changed', W, M, False))
json.dump(out, open(os.path.join(HERE, 'mutate_check.json'), 'w'), indent=1)
print('all as expected:', all(o['ok'] for o in out))
