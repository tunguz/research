"""Exhaust the support degeneracies of active triples.  See SPLITS.md."""
from itertools import product, combinations, permutations
from collections import Counter

from seven import F, LABELS, D, match, sparse, require
from controls.rigidity import matches


def patterns():
    # Supports by Alice outcome. A unitary has a nonzero determinant term
    # and no two columns have exactly one common nonzero coordinate.
    for u in product(range(1, 8), repeat=3):
        if any(x & y in (1, 2, 4) for x, y in combinations(u, 2)):
            continue
        if any(all(m >> i & 1 for m, i in zip(u, p)) for p in permutations(D)):
            yield u


def fits(u, anchor, branch, flip):
    k, t = anchor
    i, j = [h for h in D if h != k]
    if not branch:  # both components of each plane ray are nonzero
        return (u[t] >> i & 1) == (u[t] >> j & 1)
    # At the unflipped sign the forbidden ray is axis i (1) or j (2).
    coord = (i, j)[(branch-1) ^ int(flip in (i, j))]
    return not (u[t] >> coord & 1)


def replay():
    frames = list(patterns())
    require(len(frames) == 34, "unitary support count")
    allowed = {(p, r, f): sum(1 << a for a, u in enumerate(frames) if fits(u, p, r, f))
               for p in LABELS for r in D for f in F}
    def survivors(chosen):
        def rec(i, state, assignments):
            if i == len(chosen):
                yield assignments
                return
            p = chosen[i]
            for r in D:
                new = [s & allowed[p, r, f] for s, f in zip(state, F)]
                if all(new):
                    yield from rec(i+1, new, assignments+(r,))
        return list(rec(0, [(1 << len(frames))-1]*4, ()))

    cases = Counter()
    for n in (6, 7):
        for chosen in combinations(LABELS, n):
            if n == 6 and len({k for k, t in chosen}) != 2:
                continue
            sample = sparse(chosen, 4)
            sample["rows"] = [r.replace("1", "?") for r in sample["rows"]]
            require(sum(s.count("0") for s in sample["rows"]) == n*8, "number of zeros")
            require(not matches(sample) and not match(sample), "rank condition lost")
            if n == 6:
                require(matches(sample, active=True), "six-input trigger")
            else:
                require(match(sample, active=True) == chosen, "seven-input trigger")
            opts = survivors(chosen)
            counts = Counter(t for k, t in chosen)
            expected = {(0,)*n}
            if 1 in counts.values():
                only = next(i for i, (k, t) in enumerate(chosen) if counts[t] == 1)
                expected.update((0,)*only + (b,) + (0,)*(n-only-1) for b in (1, 2))
            require(set(opts) == expected, "uncovered split case")
            cases[n, len(opts)] += 1
    require(cases == {(6,1): 3, (7,1): 27, (7,3): 9}, "split census")
    # In the duplicate-basis branch, for each assignment of a vector to
    # one of the two other blocks, at most one pair chooses each other.
    for choices in product(*[[j for j in D if j != i] for i in D]):
        require(sum(choices[i] == j and choices[j] == i for i, j in combinations(D,2)) <= 1,
                "three-vector bound")
    print("PASS active triples, 34 support patterns, 3 six- and 36 seven-input choices,",
          sum(count * 3**n for (n, _), count in cases.items()), "plane assignments")


if __name__ == "__main__":
    replay()
