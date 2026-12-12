#!/usr/bin/env python3
"""Independent exact check of followup/real-analogue-game.json (5 x 11 game).

Reads ONLY the JSON (no code from followup/).  All arithmetic is exact
(fractions.Fraction on integers).  Checks:
  1. every Alice setting is a projective measurement (rank-one effects
     w v v^T with E^2 = E, E_a E_b = 0 for a != b, sum = I);
  2. every Bob setting is a POVM (effects w v v^T, w > 0, v != 0, sum = I);
  3. the state |psi> = sum_ij M_ij |ij> / ||M|| from the JSON coefficient
     matrix M; P(a,b|x,y) = tr(M^T A M B^T) / tr(M^T M) (real M), P >= 0,
     sum_ab P = 1 for every (x,y);
  4. predicate V = [P > 0] on all 55 question pairs (uniform distribution):
     quantum winning probability is exactly 1;
  5. classical value: max over all 3^5 Alice words and all Bob responses of
     the winning probability, computed exactly; must be < 1;
  6. cumulative surviving-word counts after each Bob setting, and
     irredundancy (dropping any one Bob setting leaves a surviving word);
  7. the JSON settings coincide with the verbal description in
     followup/README.md (re-built here from the description).
"""
import itertools
import json
import sys
from fractions import Fraction as Fr

PATH = sys.argv[1] if len(sys.argv) > 1 else \
    '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/followup/real-analogue-game.json'


def mat_eff(o):
    w = Fr(o['weight'][0], o['weight'][1])
    v = o['vector']
    return [[w * v[i] * v[j] for j in range(3)] for i in range(3)]


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def tr(A):
    return sum(A[i][i] for i in range(3))


def T(A):
    return [[A[j][i] for j in range(3)] for i in range(3)]


def madd(A, B):
    return [[A[i][j] + B[i][j] for j in range(3)] for i in range(3)]


I3 = [[Fr(int(i == j)) for j in range(3)] for i in range(3)]
Z3 = [[Fr(0)] * 3 for _ in range(3)]


def main():
    g = json.load(open(PATH))
    M = [[Fr(c) for c in row] for row in g['state']]
    alice = [[mat_eff(o) for o in s] for s in g['alice']]
    bob = [[mat_eff(o) for o in s] for s in g['bob']]
    out = {'alice_settings': len(alice), 'bob_settings': len(bob),
           'bob_outcomes': [len(s) for s in bob]}
    # 1. Alice projective
    for s, raw in zip(alice, g['alice']):
        assert len(s) == 3
        S = Z3
        for E in s:
            S = madd(S, E)
            assert mm(E, E) == E and tr(E) == 1
        assert S == I3
        for a, b in itertools.permutations(range(3), 2):
            assert mm(s[a], s[b]) == Z3
        for o in raw:
            assert any(o['vector']) and Fr(*o['weight']) > 0
    # 2. Bob POVMs
    for s, raw in zip(bob, g['bob']):
        S = Z3
        for E in s:
            S = madd(S, E)
        assert S == I3
        for o in raw:
            assert any(o['vector']) and Fr(*o['weight']) > 0   # w v v^T is PSD rank one
    # 3. probabilities
    nrm = tr(mm(T(M), M))
    P = {}
    for x, A in enumerate(alice):
        for y, B in enumerate(bob):
            tot = Fr(0)
            for a, Ea in enumerate(A):
                for b, Fb in enumerate(B):
                    p = tr(mm(mm(mm(T(M), Ea), M), T(Fb))) / nrm
                    assert p >= 0
                    P[x, y, a, b] = p
                    tot += p
            assert tot == 1, (x, y, tot)
    V = {k: (p > 0) for k, p in P.items()}
    nq = len(alice) * len(bob)
    qwin = sum(P[k] * V[k] for k in P) / nq
    assert qwin == 1
    out['quantum_winning_probability'] = str(qwin)
    out['accepted_pairs_fraction'] = str(Fr(sum(V.values()), len(V)))
    # 5. classical value (deterministic strategies suffice; shared randomness is a mixture)
    words = list(itertools.product(range(3), repeat=len(alice)))
    best = Fr(-1)
    n_perfect = 0
    for w in words:
        score = 0
        for y, B in enumerate(bob):
            score += max(sum(V[x, y, w[x], b] for x in range(len(alice))) for b in range(len(B)))
        val = Fr(score, nq)
        best = max(best, val)
        if score == nq:
            n_perfect += 1
    assert n_perfect == 0 and best < 1
    out['alice_words'] = len(words)
    out['words_with_perfect_classical_completion'] = n_perfect
    out['classical_value_exact'] = str(best)

    # 6. survival / irredundancy
    def survives(w, y):
        return any(all(V[x, y, w[x], b] for x in range(len(alice))) for b in range(len(bob[y])))
    surv = set(words)
    counts = []
    for y in range(len(bob)):
        surv = {w for w in surv if survives(w, y)}
        counts.append(len(surv))
        if y == 8:
            # the three survivors of the nine projective bases, as ray sets
            nine = sorted(sorted(tuple(g['alice'][x][w[x]]['vector']) for x in range(len(alice)))
                          for w in surv)
            out['survivors_after_nine_projective_bases_as_rays'] = nine
            # README: these are the three constant words; in ray terms, for each axis e_k,
            # e_k together with the four rays having |coordinate k| = 1.
            expect = []
            for k in range(3):
                ws = [tuple(int(i == k) for i in range(3))]
                for s in g['alice'][1:]:
                    ws += [tuple(o['vector']) for o in s if abs(o['vector'][k]) == 1]
                expect.append(sorted(ws))
            assert nine == sorted(expect)
    out['cumulative_survivors'] = counts
    irred = []
    for drop in range(len(bob)):
        left = [w for w in words if all(survives(w, y) for y in range(len(bob)) if y != drop)]
        irred.append(len(left))
    assert all(c > 0 for c in irred)
    out['survivors_when_dropping_each_bob_setting'] = irred
    # 7. compare with the verbal description
    desc_alice = [[(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    for s, t in itertools.product((-1, 1), repeat=2):
        desc_alice.append([(1, 2 * s, 2 * t), (2, s, -2 * t), (2, -2 * s, t)])
    desc_bob = []
    for i, j in itertools.combinations(range(3), 2):
        k = 3 - i - j
        for a, b in ((1, 1), (1, 2), (2, 1)):
            e = [0, 0, 0]; e[k] = 1
            u = [0, 0, 0]; u[i], u[j] = a, b
            v = [0, 0, 0]; v[i], v[j] = b, -a
            desc_bob.append([tuple(e), tuple(u), tuple(v)])
    for swap in (False, True):
        fr = []
        for r in (1, 3):
            for s2, s3 in itertools.product((-2, 2), repeat=2):
                v = [r, s2, s3]
                if swap:
                    v[0], v[1] = v[1], v[0]
                fr.append(tuple(v))
        desc_bob.append(fr)

    def rayset(vs):
        def nr(v):
            k = next(c for c in v if c)
            return tuple(c if k > 0 else -c for c in v)
        return sorted(nr(tuple(v)) for v in vs)
    js_alice = [rayset([o['vector'] for o in s]) for s in g['alice']]
    js_bob = [rayset([o['vector'] for o in s]) for s in g['bob']]
    assert sorted(js_alice) == sorted(rayset(s) for s in desc_alice)
    assert js_bob == [rayset(s) for s in desc_bob]
    # weights of the eight-outcome settings: 5/128 for r = 1, 3/128 for r = 3
    for s in g['bob'][9:]:
        for o in s:
            r = sorted(abs(c) for c in o['vector'])
            r = 1 if r[0] == 1 else 3
            assert Fr(*o['weight']) == Fr(5 if r == 1 else 3, 128)
    out['json_matches_README_description'] = True
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
