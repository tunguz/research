#!/usr/bin/env python3
"""Sensitivity test: the exact verifier must REJECT deliberately broken selection rules.
M1: tied frames choose a random vector (no tie-break functional).
M2: s3 = 0, functional taken on UNFILTERED transverse coords (depends on y3, which the
    filtered vector does not see).  The README's rule (functional on filtered transverse
    vectors) must still pass on the very same instances.
"""
import random, json
from fractions import Fraction as F
from exact_triangle_verify import (make_instance, live, c1, verify_selection, method_A, rg, G,
                                   ZERO)

def method_mut(frames, s, rng, mode):
    L = [live(fr, s) for fr in frames]
    w1, w2 = rg(rng, 5), rg(rng, 5)
    if w2.iszero(): w2 = G(1)
    f = lambda y: (w1.conj() * (y[1] / y[0]) + w2.conj() * (y[2] / y[0])).r
    sel = []
    for vs in L:
        cs = [c1(y, s) for y in vs]
        if max(cs) > F(1, 2):
            sel.append(rng.choice([y for y, c in zip(vs, cs) if c > F(1, 2)]))
        elif mode == 'M1':
            sel.append(rng.choice(vs))
        else:
            cand = [y for y in vs if f(y) > 0] or vs
            sel.append(rng.choice(cand))
    return sel

if __name__ == '__main__':
    rng = random.Random(4242)
    out = {}
    for name, s, mode in (('M1_s=(2,1,1)', (2, 1, 1), 'M1'), ('M1_s=(5,3,2)', (5, 3, 2), 'M1'),
                          ('M2_s=(1,1,0)', (1, 1, 0), 'M2')):
        s = tuple(F(x) for x in s)
        bad = goodA = 0; n = 300
        for _ in range(n):
            frames = make_instance(s, rng, True, 'alltied')
            if not verify_selection(method_mut(frames, s, rng, mode), s): bad += 1
            selA, _ = method_A(frames, s, rng)
            goodA += verify_selection(selA, s)
        out[name] = dict(instances=n, mutated_rule_failures=bad, readme_rule_successes=goodA)
        print(name, out[name], flush=True)
    json.dump(out, open('results/mutation_test.json', 'w'), indent=1)
