#!/usr/bin/env python3
"""Mutation tests (skeptic Z2): do the track's verify_certs.py and the
independent checker reject corrupted pairW certificates?

Mutants (written to ./mutants/, never touching the track's files):
  m1  one pair certificate deleted
  m2  H_pair[0][0] raised so that -(H_pair + sum H_j) is no longer PD
  m3  H_pair[0][0] lowered a lot (breaks a line / plane constraint)
  m4  anticlique word replaced by a word without certificates
  m5  generator changed (different configuration)
  m6  LOOPHOLE probe: one pair's certificate replaced by H_pair = 0,
      words = [], H = [-I]  (no word matrix is checked by zip(); -(0 - I) = I)
  m7  LOOPHOLE probe on a FALSE statement: append a 10th word (a word that is
      certainly compatible with others, e.g. a duplicate-shifted word) and give
      every new pair the m6 fake certificate -> claims '>= 10 at every state'
"""
import copy
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
SRC = PC + '/round2/phasecopy/certs/pairsW_c152.json'
VER = PC + '/round2/phasecopy/verify_certs.py'
MUT = os.path.join(HERE, 'mutants')
os.makedirs(MUT, exist_ok=True)

base = json.load(open(SRC))


def frac_add(s, d):
    from fractions import Fraction as F
    return str(F(s) + F(d))


muts = {}
m = copy.deepcopy(base); m['pairs'] = m['pairs'][1:]; muts['m1_pair_deleted'] = m
m = copy.deepcopy(base); m['pairs'][0]['H_pair'][0][0][0] = frac_add(m['pairs'][0]['H_pair'][0][0][0], 2); muts['m2_not_pd'] = m
m = copy.deepcopy(base); m['pairs'][0]['H_pair'][0][0][0] = frac_add(m['pairs'][0]['H_pair'][0][0][0], -5000); muts['m3_cone_violated'] = m
m = copy.deepcopy(base)
new = [2, 2, 2, 2, 2, 2, 2]
assert new not in m['words']
m['words'][0] = new; muts['m4_word_replaced'] = m
m = copy.deepcopy(base); m['gen'] = [1, 1]; muts['m5_gen_changed'] = m
ZERO = [["0", "0"]] * 3
fakeH0 = [[["0", "0"], ["0", "0"], ["0", "0"]] for _ in range(3)]
minusI = [[["-1" if i == j else "0", "0"] for j in range(3)] for i in range(3)]
m = copy.deepcopy(base)
m['pairs'][0]['H_pair'] = fakeH0
m['pairs'][0]['words'] = []
m['pairs'][0]['H'] = [minusI]
muts['m6_fake_pair_cert'] = m
# m7: extend the anticlique by an arbitrary extra word with fake certificates
m = copy.deepcopy(base)
extra = [0, 0, 0, 0, 0, 0, 0]
assert extra not in m['words']
for w in m['words']:
    m['pairs'].append({'pair': [w, extra], 'H_pair': fakeH0, 'words': [], 'H': [minusI]})
m['words'].append(extra)
m['lower_bound_settings'] = len(m['words'])
muts['m7_false_bound_via_loophole'] = m

res = {}
for k, m in muts.items():
    p = os.path.join(MUT, k + '.json')
    json.dump(m, open(p, 'w'))
    out = subprocess.run([sys.executable, '-B', VER, p], capture_output=True, text=True)
    line = [l for l in out.stdout.splitlines() if l.startswith(k)]
    res[k] = {'track_verifier': line[0] if line else out.stdout + out.stderr}
    print('%-30s track verifier: %s' % (k, res[k]['track_verifier'][60:] if line else res[k]['track_verifier']), flush=True)

# independent checker on the same mutants
sys.path.insert(0, HERE)
import indep_verify as IV  # noqa: E402


def indep(path):
    import itertools
    cert = json.load(open(path))
    try:
        bases, _ = IV.build_config(cert['seed_columns_Zomega'], cert['gen'])
        if len(bases) != cert['m']:
            return 'FAIL (m)'
        words = [tuple(w) for w in cert['words']]
        assert len(set(words)) == len(words)
        pairs = {frozenset([tuple(c['pair'][0]), tuple(c['pair'][1])]): c for c in cert['pairs']}
        for u, v in itertools.combinations(words, 2):
            c = pairs.get(frozenset([u, v]))
            if c is None:
                return 'FAIL (missing pair)'
            Hp = IV.pmat(c['H_pair'])
            if not IV.herm(Hp) or not IV.pair_ok(bases, c['pair'][0], c['pair'][1], Hp)[0]:
                return 'FAIL (pair cone)'
            Hs = [IV.pmat(H) for H in c['H']]
            if len(Hs) != len(c['words']):
                return 'FAIL (H/words length mismatch)'
            for w, H in zip(c['words'], Hs):
                if not IV.word_ok(bases, w, H):
                    return 'FAIL (word cone)'
            S = [[IV.ZERO] * 3 for _ in range(3)]
            for M in [Hp] + Hs:
                S = [[S[i][j] - M[i][j] for j in range(3)] for i in range(3)]
            if not IV.charpoly_pd(S)[0]:
                return 'FAIL (not PD)'
        return 'OK >= %d' % len(words)
    except AssertionError as e:
        return 'FAIL (assert %r)' % (e,)


for k in muts:
    r = indep(os.path.join(MUT, k + '.json'))
    res[k]['independent'] = r
    print('%-30s independent: %s' % (k, r), flush=True)
json.dump(res, open(os.path.join(HERE, 'mutation_tests.json'), 'w'), indent=1)
