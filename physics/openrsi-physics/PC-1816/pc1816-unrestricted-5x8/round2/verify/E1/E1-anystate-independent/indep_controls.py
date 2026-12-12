#!/usr/bin/env python3
"""Consistency and negative controls for indep_verify.py (own code).

1. Transpose consistency: in the steered ('conj') convention the same proof
   must pass after conjugating every certificate (H -> conj H, v -> conj v),
   because C_conj(T) = C_plain(T)^T.
2. Mutations that must be rejected.
"""
import copy
import json
import sys

import indep_verify as V

ROOT = sys.argv[1]
OUT = sys.argv[2]
W0 = json.load(open(ROOT + '/cert_W.json'))
P0 = json.load(open(ROOT + '/cert_P435.json'))
M0 = json.load(open(ROOT + '/cert_member.json'))
lines = []


def log(s):
    lines.append(s)
    print(s, flush=True)


def conjH(h):
    return [h[0], h[1], h[2], h[3], -h[4], h[5], -h[6], h[7], -h[8]]


def run(W, P, M, conv, tag):
    cfg = V.Config(P['bases'], conv)
    quiet = []
    okW, rank = V.part_W(W, cfg, quiet.append)
    okM = V.part_member(M, cfg, quiet.append)
    goods = [V.good_masks(h, cfg) for h in P['certs']]
    okP, info = V.part_P(P, cfg, quiet.append, goods)
    log('%-55s W=%s member=%s P=%s  | %s' % (tag, okW, okM, okP, quiet[-1][:150] if quiet else ''))
    return okW, okM, okP


res = {}
# 1. transposition consistency
Wc = copy.deepcopy(W0)
for t in Wc['tight']:
    t['H'] = conjH(t['H'])
Pc = copy.deepcopy(P0)
Pc['certs'] = [conjH(h) for h in P0['certs']]
Mc = copy.deepcopy(M0)
for e in Mc['words']:
    e['terms'] = [[[[p, -q] for p, q in vec], c] for vec, c in e['terms']]
res['conj_convention_with_conjugated_certs'] = run(Wc, Pc, Mc, 'conj', 'conj convention, conjugated certificates')
res['plain_baseline'] = run(W0, P0, M0, 'plain', 'plain convention, original certificates')

# 2. mutations (plain convention)
muts = {}
m = copy.deepcopy(W0); m['tight'][0]['H'][3] = -4           # off-diagonal entry
muts['W_offdiag_entry'] = (m, P0, M0)
m = copy.deepcopy(W0); m['tight'][0]['c'] = '2'             # weights no longer sum to zero
muts['W_weight'] = (m, P0, M0)
m = copy.deepcopy(W0); m['tight'][0]['word'] = [1, 0, 0, 0, 0, 0]   # dual attached to another word
muts['W_word_swap'] = (m, P0, M0)
m = copy.deepcopy(W0); m['tight'] = m['tight'][1:]          # drop one dual: sum no longer zero
muts['W_drop_one'] = (m, P0, M0)
m = copy.deepcopy(M0); m['words'][0]['terms'][0][1] = '1/289'
muts['member_weight'] = (W0, P0, m)
m = copy.deepcopy(P0); m['U'] = 23
muts['P_U23'] = (W0, m, M0)
m = copy.deepcopy(P0); m['weights'] = list(m['weights']); m['weights'][m['weights'].index(1)] = 2
muts['P_weight_bump'] = (W0, m, M0)
# remove every certificate that refutes the first listed heavy pair
cfg = V.Config(P0['bases'], 'plain')
words = [tuple(w) for w in P0['test_set']]
wts = P0['weights']
tgt = None
for i, j in P0['incompatible_pairs']:
    if wts[i] + wts[j] > P0['U']:
        tgt = (i, j)
        break
need = cfg.needs([words[tgt[0]], words[tgt[1]]])
keep = []
for h in P0['certs']:
    tr, gl, gp = V.good_masks(h, cfg)
    if tr < 0 and (need[0] & ~gl) == 0 and (need[1] & ~gp) == 0:
        continue
    keep.append(h)
m = copy.deepcopy(P0); m['certs'] = keep
log('removed %d certificates refuting heavy pair %s' % (len(P0['certs']) - len(keep), tgt))
muts['P_remove_pair_certs'] = (W0, m, M0)
# scale up the trace of every certificate (h22 += big) so Tr H >= 0
m = copy.deepcopy(P0); m['certs'] = [h[:2] + [h[2] + 10 ** 12] + h[3:] for h in P0['certs']]
muts['P_trace_nonneg'] = (W0, m, M0)
# perturb rays: use a wrong basis (swap library index 19 for 18 is not done; flip one exponent)
m1 = copy.deepcopy(P0); m1['bases'] = copy.deepcopy(P0['bases']); m1['bases'][5] = [[0, 1, 3], [0, 3, 1], [0, 5, 5]][::-1]
muts['P_basis_order_permuted'] = (W0, m1, M0)
for k, (W, P, M) in muts.items():
    try:
        res[k] = run(W, P, M, 'plain', 'mutation ' + k)
    except AssertionError as e:
        res[k] = 'assertion: %s' % e
        log('mutation %s -> assertion %s' % (k, e))
json.dump(res, open(OUT, 'w'), indent=1)
