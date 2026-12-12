#!/usr/bin/env python3
"""Negative controls for verify_e1.py and verify_e1_alt.py: mutated
certificates must be REJECTED (AssertionError).  Standard library only.
Usage: python3 negative_controls.py"""
import copy
import io
import json
import os
import random
import sys
import contextlib
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_e1 as V      # noqa: E402
import verify_e1_alt as A  # noqa: E402

P42 = json.load(open(os.path.join(HERE, 'cert_P42.json')))
I36 = json.load(open(os.path.join(HERE, 'cert_I36.json')))
W = json.load(open(os.path.join(HERE, 'cert_W.json')))
MEM = json.load(open(os.path.join(HERE, 'cert_member.json')))


def rejected(fn, data):
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            fn(data)
    except AssertionError:
        return True
    except (KeyError, IndexError, StopIteration, ValueError):
        return True
    return False


def run():
    rnd = random.Random(1)
    results = []

    def control(name, mutate, fns):
        for fname, fn, base in fns:
            d = copy.deepcopy(base)
            mutate(d)
            ok = rejected(fn, d)
            results.append((name, fname, ok))
            print('%-60s %-14s %s' % (name, fname, 'rejected (good)' if ok else 'ACCEPTED (BAD)'), flush=True)

    p3 = [('verify_e1', V.part_III, P42), ('verify_e1_alt', A.part3, P42)]
    p1 = [('verify_e1', V.part_I, I36), ('verify_e1_alt', A.part1, I36)]
    p2 = [('verify_e1', V.part_II, W), ('verify_e1_alt', A.part2, W)]

    # Part III (weighted pairs)
    control('P42: raise U-relevant weight of one orbit-5 word to 2', lambda d: d['weights'].__setitem__(
        next(i for i, x in enumerate(d['weights']) if x == 1), 7), p3)
    control('P42: lower U to 5', lambda d: d.__setitem__('U', 5), p3)
    # add a compatible pair to the incompatible list
    def add_compatible(d):
        listed = set(map(tuple, d['incompatible_pairs']))
        n = len(d['test_set'])
        extra = next((i, j) for i in range(n) for j in range(i + 1, n) if (i, j) not in listed)
        d['incompatible_pairs'].append(list(extra))
    control('P42: claim a compatible pair incompatible', add_compatible, p3)
    control('P42: drop all certificates', lambda d: d.__setitem__('certs', []), p3)
    def flip_trace(d):
        h = d['certs'][0]
        h[0] = h[0] + 10 * (abs(h[0]) + abs(h[1]) + abs(h[2]) + 1)
    control('P42: make one certificate trace positive', flip_trace, p3)
    def drop_half(d):
        d['certs'] = d['certs'][::2]
    control('P42: drop every second certificate', drop_half, p3)
    def change_basis(d):
        d['bases'][2][0][2] = (d['bases'][2][0][2] + 1) % 6
    control('P42: change one exponent of the bases', change_basis, p3)
    # Part I
    control('I36: drop all certificates', lambda d: d.__setitem__('certs', []), p1)
    control('I36: claim U = 0 via k = 1', lambda d: d.__setitem__('k', 1), p1)
    def scramble(d):
        for h in d['certs']:
            h[3], h[5] = h[5], h[3]
            h[4], h[8] = -h[8], h[4]
    control('I36: scramble off-diagonal entries of every certificate', scramble, p1)
    # Part II
    control('W: drop 11 of the 18 tight duals (rank < 8)', lambda d: d.__setitem__('tight', d['tight'][:7]), p2)
    control('W: set one weight c_w to 3', lambda d: d['tight'][0].__setitem__('c', '3'), p2)
    def perturb(d):
        d['tight'][0]['H'][3] += 1
        d['tight'][0]['H'][0] -= 0
    control('W: perturb one off-diagonal entry of a tight dual', perturb, p2)
    def swap_word(d):
        d['tight'][0]['word'] = d['tight'][1]['word']
    control('W: attach a dual to the wrong word', swap_word, p2)
    p4 = [('verify_e1', V.part_IV, MEM), ('verify_e1_alt', A.part4, MEM)]
    control('member: drop one word', lambda d: d['words'].pop(100), p4)
    def bump(d):
        t = d['words'][5]['terms'][0]
        t[1] = str(Fraction(t[1]) * 2)
    control('member: double one POVM weight', bump, p4)
    def move(d):
        d['words'][7]['word'] = d['words'][8]['word']
    control('member: attach a POVM to another word (duplicate word)', move, p4)
    def swapvec(d):
        a, b = d['words'][3], d['words'][400]
        a['terms'], b['terms'] = b['terms'], a['terms']
    control('member: swap the POVMs of two words', swapvec, p4)
    bad = [r for r in results if not r[2]]
    print('negative controls: %d run, %d rejected, %d accepted' % (len(results), len(results) - len(bad), len(bad)))
    return results


if __name__ == '__main__':
    run()
