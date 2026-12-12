"""One true triple. Regenerate and enlarge the Round 47 single-hub search."""

from pathlib import Path
from itertools import combinations, product
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "round47" / "heavy"))
from keys import canonical, need, slots


def expand(word, groups, copy):
    """Repeat the last slot in the given groups."""
    j = len(word) - 1
    return word + copy, tuple(
        tuple(z | ((((1 << len(copy)) - 1) << (j + 1)) if z >> j & 1 else 0) for z in h)
        for h in groups
    )


def complete(word, groups):
    """An x-copy can be selected simultaneously in every enlarged group."""
    names = "".join(sorted(set(word) - {"0"}))
    free = sum(
        (1 << i)
        for i in range(10, 14)
        if sum(c >> i & 1 for h in groups for c in h) < 2
    )
    maximal = []
    for k in range(len(names), 0, -1):
        for subset in combinations(names, k):
            if any(set(subset) <= t for t in maximal):
                continue
            keep = set(names) - set(subset)
            W = [
                sum(z) | (1 << 14)
                for z in product(
                    *[
                        [1 << i for i, x in enumerate(word) if x == a]
                        for a in sorted(keep)
                    ]
                )
            ]
            unmet = [w for w in W if not any(all(c & w for c in h) for h in groups)]
            need(
                not unmet or any(not w & free for w in unmet), "possible omitted group"
            )
            if unmet:
                continue
            maximal.append(set(subset))
            yield canonical(*expand(word, groups, "".join(subset)))


def project(word, groups):
    keep = set(word[:10])
    ix = [i for i, t in enumerate(word) if t in keep]

    def f(z):
        return sum((z >> i & 1) << j for j, i in enumerate(ix))

    w = "".join(word[i] for i in ix)
    g = [tuple(sorted(set(map(f, h)))) for h in groups if any(x & 1023 for x in h)]
    need(len(w) == 12 and ix[-1] == 14, "projection")
    # Mark x with a singleton input; every projected cycle group has size at least two slots.
    need(min(map(len, g)) >= 2, "marker")
    a, g = canonical(w, g + [(2048,)])
    (x,) = [h[0] for h in g if len(h) == 1]
    return x, tuple(h for h in g if len(h) > 1)


def lift(key):
    x, groups = key
    outside = [
        1 << i
        for i in range(12)
        if sum(bool((z & (z - 1)) and (z >> i & 1)) for h in groups for z in h) < 2
    ]
    need(len(outside) == 2 and x in outside, "missing x")
    u, v = x, next(j for j in outside if j != x)
    X = (x.bit_length() - 1) // 3
    for paired in (False, True):
        g = list(groups) + [(u, 0), (v, 0)] + ([(u, v)] if paired else [(u, v, 0)] * 2)
        blocks = [m for h in g for m in h]
        ranges = []
        t = 0
        for h in g:
            ranges.append(((1 << len(h)) - 1) << t)
            t += len(h)
        eligible = [
            i
            for i, z in enumerate(blocks)
            if not z & ~(u | v) and (i < sum(map(len, groups)) or not z)
        ]
        tests = []
        for k in range(3):
            for q in combinations(eligible, k):
                mask = sum(1 << i for i in q)
                if not any((mask & h) == h for h in ranges):
                    tests.append(mask)
        xzeros = sum(1 << i for i, z in enumerate(blocks) if z & x)
        raw = []
        for c in product(*(range(j, j + 3) for j in range(0, 12, 3))):
            W = sum(1 << i for i in c)
            hits = sum(1 << i for i, z in enumerate(blocks) if z & W)
            if any(not h & ~hits for h in ranges):
                continue
            raw.append(hits)
        for choice in range(16):
            if choice >> X & 1:
                continue
            # Fifth x optional. Include if allowed and recheck the simultaneous words.
            names = [i for i in range(4) if choice >> i & 1]
            w = "000111222333" + "".join(map(str, names))
            words = set(raw)
            for c in product(
                *[
                    [1 << j for j in range(3 * i, 3 * i + 3)]
                    for i in range(4)
                    if i != X and i not in names
                ]
            ):
                W = sum(c) | x
                hits = sum(1 << i for i, z in enumerate(blocks) if z & W)
                if any(not h & ~hits for h in ranges):
                    continue
                words.add(hits)

            def ok(t):
                return all(any(not h & ~(t | hits) for h in ranges) for hits in words)

            accepted = []
            for c in tests:
                if not any(q & c == q for q in accepted) and ok(c):
                    accepted.append(c)
            if not accepted:
                continue
            if ok(xzeros):
                accepted.append(xzeros)
            elif not choice:
                continue
            zeros = [xzeros] * len(names) + accepted
            cols = [
                m + sum((1 << (12 + k)) for k, q in enumerate(zeros) if q >> i & 1)
                for i, m in enumerate(blocks)
            ]
            yield canonical(
                w + "4" * len(accepted),
                tuple(tuple(cols[i] for i in slots(h)) for h in ranges),
            )


def generate(rows):
    direct = set()
    proj = set()
    for w, g in rows:
        if len(set(w[:10])) == 4 and "0" in w[:10]:
            proj.add(project(w, g))
        else:
            direct.update(complete(w, g))
    lifted = {z for p in proj for z in lift(p)}
    need((len(direct), len(proj), len(lifted)) == (78, 180, 2384), "one triple totals")
    print("PASS one triple, 78 direct games, 180 projections, 2384 lifts", flush=True)
    return direct | lifted
