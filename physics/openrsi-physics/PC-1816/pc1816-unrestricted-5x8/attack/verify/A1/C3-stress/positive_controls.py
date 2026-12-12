#!/usr/bin/env python3
"""Positive/negative controls for claim C3 on KNOWN perfect strategies (exact arithmetic).

(1) Cabello's 5x9 game (complex, field Q(sqrt(-3))): the kit's pinned control JSON
    ../../../../../../pc1816-agent-kit/projective/control-game.json (SHA-256 checked).
(2) The real analogue 5x11 game from ../../../../followup/real-analogue-game.json.

For each: maximally entangled state psi = sum_i |ii> (unnormalised; the identity is
homogeneous so normalisation is irrelevant for zero patterns and for equality up to the
common factor 1/3).  Compute, exactly,
   (a) the zero pattern from the full 9x9 Born rule psi^dag (E (x) F) psi,
   (b) the zero pattern from the frame formula u_A = D^1/2 conj(alpha), u_B = D^1/2 beta,
   (c) the zero pattern from the WRONG frame formula without conjugation,
and count surviving deterministic Alice words (words not excluded by any Bob input)
under (a), (b), (c).  Expected: (a) == (b), and 0 surviving words (the known result).
Writes results/positive_controls.json.
"""
import json
import os
from fractions import Fraction as Fr
from hashlib import sha256
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))       # pc1816-unrestricted-5x8
KIT = os.path.abspath(os.path.join(ROOT, '..', 'pc1816-agent-kit'))
CABELLO = os.path.join(KIT, 'projective', 'control-game.json')
CABELLO_SHA = "ad30f60095a2c219d257ad6da13a6bb55e94c276c54eeba62e3ec5226b8b9772"
REAL = os.path.join(ROOT, 'followup', 'real-analogue-game.json')


class Q3:
    """a + b*r with r^2 = -3 (r = i sqrt 3), Fraction parts."""
    __slots__ = ('a', 'b')

    def __init__(self, a, b=0):
        self.a, self.b = Fr(a), Fr(b)

    def __add__(self, o):
        o = o if isinstance(o, Q3) else Q3(o)
        return Q3(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __mul__(self, o):
        o = o if isinstance(o, Q3) else Q3(o)
        return Q3(self.a * o.a - 3 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def conj(self):
        return Q3(self.a, -self.b)

    def abs2(self):
        return self.a * self.a + 3 * self.b * self.b

    def iszero(self):
        return self.a == 0 and self.b == 0


Z = Q3(0)


def coord(value):
    if type(value) is int:
        return Q3(value)
    (a, real_surd), (imag_const, b) = value
    assert real_surd == 0 and imag_const == 0
    return Q3(a, b)


def read(path, sha=None):
    raw = open(path, 'rb').read()
    if sha:
        assert sha256(raw).hexdigest() == sha
    g = json.loads(raw)
    assert g['number_system']['polynomial'] == [-3, 0, 1]
    assert g['state'] == [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    sides = {}
    for side in ('alice', 'bob'):
        povms = []
        for base in g[side]:
            effs = []
            for e in base:
                v = [coord(z) for z in e['vector']]
                w = Fr(e['weight'][0], e['weight'][1])
                effs.append((v, w))
            # POVM completeness, exact
            for i in range(3):
                for j in range(3):
                    sij = sum((v[i] * v[j].conj() * w for v, w in effs), Z)
                    assert sij.a == (1 if i == j else 0) and sij.b == 0, (side, i, j)
            povms.append(effs)
        sides[side] = povms
    return sides


def born_full(EA, EB):
    psi = [Z] * 9
    for k in range(3):
        psi[3 * k + k] = Q3(1)
    K = [[EA[j][jp] * EB[k][kp] for jp in range(3) for kp in range(3)]
         for j in range(3) for k in range(3)]
    val = Z
    for r in range(9):
        for c in range(9):
            val = val + psi[r].conj() * K[r][c] * psi[c]
    assert val.b == 0
    return val.a


def emat(v, w):
    return [[v[i] * v[j].conj() * w for j in range(3)] for i in range(3)]


def zero_patterns(g):
    A, B = g['alice'], g['bob']
    pat = {'born': {}, 'frame': {}, 'noconj': {}}
    nmis_val = 0
    for x, P in enumerate(A):
        for y, Q in enumerate(B):
            for a, (va, wa) in enumerate(P):
                for b, (vb, wb) in enumerate(Q):
                    p = born_full(emat(va, wa), emat(vb, wb))
                    uA = [z.conj() for z in va]          # D = I
                    uB = vb
                    ip = sum((uB[i].conj() * uA[i] for i in range(3)), Z)
                    pf = ip.abs2() * wa * wb
                    ipw = sum((uB[i].conj() * va[i] for i in range(3)), Z)
                    pw = ipw.abs2() * wa * wb
                    nmis_val += (pf != p)
                    pat['born'][(x, y, a, b)] = (p == 0)
                    pat['frame'][(x, y, a, b)] = (pf == 0)
                    pat['noconj'][(x, y, a, b)] = (pw == 0)
    return pat, nmis_val


def surviving_words(g, zero):
    A, B = g['alice'], g['bob']
    surv = []
    for word in product(*[range(len(P)) for P in A]):
        excluded = False
        for y, Q in enumerate(B):
            # y excludes word iff every Bob outcome b is zero against some selected Alice outcome
            if all(any(zero[(x, y, word[x], b)] for x in range(len(A))) for b in range(len(Q))):
                excluded = True
                break
        if not excluded:
            surv.append(word)
    return surv


def control(name, path, sha=None):
    g = read(path, sha)
    pat, nmis = zero_patterns(g)
    keys = list(pat['born'])
    rec = dict(name=name, alice_inputs=len(g['alice']), bob_inputs=len(g['bob']),
               bob_outcomes=[len(Q) for Q in g['bob']],
               outcome_pairs=len(keys),
               frame_value_mismatches_vs_born=nmis,
               zero_pairs_born=sum(pat['born'].values()),
               zero_pattern_mismatch_frame_vs_born=sum(pat['born'][k] != pat['frame'][k] for k in keys),
               zero_pattern_mismatch_noconj_vs_born=sum(pat['born'][k] != pat['noconj'][k] for k in keys))
    for key in ('born', 'frame', 'noconj'):
        sw = surviving_words(g, pat[key])
        rec['surviving_alice_words_' + key] = len(sw)
        rec['example_surviving_words_' + key] = [list(w) for w in sw[:5]]
    print(json.dumps(rec), flush=True)
    return rec


def main():
    out = [control('Cabello 5x9 (kit control-game.json)', CABELLO, CABELLO_SHA),
           control('Real analogue 5x11 (followup)', REAL)]
    ok = all(r['frame_value_mismatches_vs_born'] == 0 and r['zero_pattern_mismatch_frame_vs_born'] == 0
             and r['surviving_alice_words_born'] == 0 and r['surviving_alice_words_frame'] == 0 for r in out)
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    json.dump(dict(controls=out, all_pass=ok), open(os.path.join(HERE, 'results', 'positive_controls.json'), 'w'), indent=1)
    print('ALL PASS:', ok)
    assert ok


if __name__ == '__main__':
    main()
