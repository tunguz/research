#!/usr/bin/env python3
"""Round 43 six-anchor test. See RIGIDITY.md for the dimension-three proof."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
import json
from pathlib import Path

D = range(3)
FLIPS = (None, 2, 1, 0)
ORDERS = tuple(permutations(D))


def folded(c, i, flip):
    """Whether the signs at c and i differ in the indicated setting."""
    return flip in (c, i)


def conditions(c, i, t):
    """Entries (Alice row, Bob outcome, value) required in this anchor."""
    k = 3 - c - i
    yield c, 0, '0'
    yield i, 0, '0'
    for j in (1, 2):
        yield k, j, '0'
        yield i, j, '1'
    for x, flip in enumerate(FLIPS, 1):
        yield 3*x+t, 1 if folded(c, i, flip) else 2, '0'


def matches(mask, active=False):
    """Sufficient condition for exclusion. Alice labels fixed, Bob labels free."""
    if mask['alice'] != [3]*5 or not 6 <= len(mask['bob']) <= 8:
        return False
    rows = mask['rows']
    starts = [sum(mask['bob'][:j]) for j, size in enumerate(mask['bob']) if size == 3]
    if len(starts) < 6:
        return False
    for c in D:
        used = {0}
        for i, t in product((k for k in D if k != c), D):
            required = [(a, j, v) for a, j, v in conditions(c, i, t) if not active or v == "0"]
            possible = [1 << b for b, s in enumerate(starts)
                        if any(all(rows[a][s+perm[j]] == v for a, j, v in required)
                               for perm in ORDERS)]
            used = {old | bit for old in used for bit in possible if not bit & old}
            if not used:
                break
        if used:
            return True
    return False


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def verify_identities():
    # The signed labels realize all four combinations in the proof at every
    # possible center. The three ratio constraints use all three unordered pairs.
    for c in D:
        signs = {tuple(folded(c, i, f) for i in D if i != c) for f in FLIPS}
        require(signs == set(product((False, True), repeat=2)), 'missing sign pair')
    # If log(-q_t)+log(-q_u)=0 for every pair, the log vector is zero.
    a = [[F(t in pair) for t in D] for pair in combinations(D, 2)]
    for k in D:
        pivot = a[k][k]
        require(pivot != 0, 'singular pair equations')
        for i in D:
            if i != k:
                m = a[i][k]/pivot
                a[i] = [x-m*y for x, y in zip(a[i], a[k])]
    require(all(a[i][j] == 0 for i in D for j in D if i != j), 'pair reduction')
    # After dephasing with all moduli one, the last two coordinates at
    # each noninitial column have to be omega^1 and omega^2. Test the
    # only two orderings by the exponent differences modulo three.
    phases = tuple(permutations((1, 2)))
    ok = [(p, q) for p, q in product(phases, repeat=2)
          if sorted((x-y) % 3 for x, y in zip(p, q)) == [1, 2]]
    require(ok == [(p, p[::-1]) for p in phases], 'Fourier completion')


def main():
    verify_identities()
    mask = json.loads(Path(__file__).with_name('cabello.json').read_text())
    require(mask['alice'] == [3]*5 and mask['bob'] == [3]*9, 'Cabello shape')
    require(not matches(mask), 'cannot reject a nine-input strategy')
    # Recover each phase-to-outcome permutation from the ordered fixture.
    for c in D:
        sparse = [['?']*18 for _ in range(15)]
        used = set()
        for b, (i, t) in enumerate(product((k for k in D if k != c), D)):
            tests = tuple(conditions(c, i, t))
            require(Counter(v for _, _, v in tests) == {'0': 8, '1': 2}, 'entry counts')
            real = [j for j in range(9)
                    if all(mask['rows'][r][3*j+h] == v for r, h, v in tests)]
            require(len(real) == 1 and real[0] not in used, 'labelled anchor lookup')
            used.add(real[0])
            for r, h, v in tests:
                sparse[r][3*b+h] = v
        small = dict(alice=[3]*5, bob=[3]*6, rows=[''.join(row) for row in sparse])
        require(matches(small), 'sparse six-anchor mask missed')
        require(sum(s.count('?') for s in small['rows']) == 210, 'sparse size')
        for num, perm in enumerate(ORDERS):
            order = [3*b+j for b in reversed(range(6)) for j in perm]
            sizes = [4+num] + [3]*6 + [9]
            rows = ['?'*sizes[0] + ''.join(row[j] for j in order) + '?'*9
                    for row in small['rows']]
            require(matches(dict(alice=[3]*5, bob=sizes, rows=rows)), 'reordered anchors')
        for r, row in enumerate(small['rows']):
            for h, v in enumerate(row):
                if v != '?':
                    test = small['rows'][:]
                    test[r] = row[:h] + '?' + row[h+1:]
                    require(not matches(dict(small, rows=test)), 'missing constraint accepted')
    totals = {}
    for n in (6, 7, 8):
        accepted = 0
        for chosen in combinations(range(9), n):
            rows = [''.join(row[3*y:3*y+3] for y in chosen) for row in mask['rows']]
            flag = matches(dict(alice=[3]*5, bob=[3]*n, rows=rows))
            expected = sum(all(3*j+h in chosen for h in D) for j in D) >= 2
            require(flag == expected, 'incorrect subset classification')
            accepted += int(flag)
        totals[n] = accepted
    require(totals == {6: 3, 7: 9, 8: 9}, 'anchor totals')
    print('PASS six-anchor rigidity, 48 required zeros and 12 positives, '
          '3/84 six-, 9/36 seven-, 9/9 eight-input subsets')


if __name__ == '__main__':
    main()
