"""Exact finite steps of the seven-input obstruction. See SEVEN.md."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import json

D = range(3)
F = (None, 2, 1, 0)
PERMS = tuple(permutations(D))
# Label each anchor (omitted coordinate k, signed Alice column t).
LABELS = tuple(product(D, D))


def requirements(k, t):
    for i in D:
        for j in D:
            if j == 0:
                if i != k:
                    yield i, j, "0"
            else:
                yield i, j, "0" if i == k else "1"
    for s, flip in enumerate(F, 1):
        yield 3*s+t, (2 if flip in (None, k) else 1), "0"


def match(mask, active=False):
    """Find seven distinct anchors. Drop the positives only for active triples."""
    if mask["alice"] != [3]*5 or len(mask["bob"]) not in (7, 8):
        return None
    starts = [sum(mask["bob"][:j]) for j, size in enumerate(mask["bob"]) if size == 3]
    if len(starts) < 7:
        return None
    rows = mask["rows"]
    options = {}
    for k, t in LABELS:
        conditions = [(i, j, z) for i, j, z in requirements(k, t) if not active or z == "0"]
        options[k, t] = [1 << b
                         for b, a in enumerate(starts) for order in PERMS
                         if all(rows[i][a+order[j]] == z for i, j, z in conditions)]
    for chosen in combinations(LABELS, 7):
        used = {0}
        for k, t in chosen:
            used = {u | b for u in used for b in options[k, t] if not u & b}
            if not used:
                break
        if used:
            return chosen
    return None


def sparse(chosen, free=0):
    rows = [["?"]*(3*len(chosen)+free) for i in range(15)]
    for b, (k, t) in enumerate(chosen):
        for i, j, z in requirements(k, t):
            rows[i][3*b+j] = z
    return dict(alice=[3]*5, bob=[3]*len(chosen)+([free] if free else []),
                rows=["".join(r) for r in rows])


def signatures():
    """Supersets of all possible zero sets for an extra nonzero vector."""
    # At most two slots, or a coordinate and its two signed partners,
    # or three different signed labels (excluding a whole basis).
    yield from combinations(range(15), 2)
    for k, t in LABELS:
        for j in (1, 2):
            yield (k,) + tuple(i for i, h, v in requirements(k, t) if i >= 3 and h == j)
    for triple in combinations(range(3, 15), 3):
        if len({i % 3 for i in triple}) == 3 and len({i//3 for i in triple}) > 1:
            yield triple


def require(test, msg):
    if not test:
        raise ValueError(msg)


def replay():
    control = json.loads((Path(__file__).parent / "controls/cabello.json").read_text())
    rows = control["rows"]
    # Derive all 27 zero sets in the reference labelling from the sign rule.
    zeros = {}
    for k, t in LABELS:
        cols = tuple(frozenset(i for i, h, z in requirements(k, t) if j == h and z == "0")
                     for j in D)
        hits = [b for b in range(9) if cols == tuple(
            frozenset(i for i in range(15) if rows[i][3*b+j] == "0") for j in D)]
        require(len(hits) == 1, "wrong signed reference")
        zeros[k, t] = cols
    require(len(set(zeros.values())) == 9, "anchor collision")
    # On the three edges, flipping any coordinate changes exactly two
    # ratios. The three equations on log magnitudes are nonsingular.
    matrix = [[int(k != i) for k in D] for i in D]
    require(matrix == [[0,1,1],[1,0,1],[1,1,0]], "ratio signs")
    a, b, c = matrix
    require(sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])
                for i in D) == 2, "ratio determinant")
    sigs = list(signatures())
    require(len(sigs) == len(set(sigs)) == 183, "plane list")
    stats = Counter()
    for chosen in combinations(LABELS, 7):
        counts = Counter(t for k, t in chosen)
        require(set(counts) == set(D) and max(counts.values()) == 3, "no full column")
        require(set(k for k, t in chosen) == set(D), "missing axis")
        # An incomplete column with >=2 pairs is transported by the
        # two perfect matchings between equal projected signs.
        for t in D:
            axes = [k for k, u in chosen if u == t]
            if len(axes) < 2:
                continue
            reached = {None}
            for _ in F:
                reached.update(g for g in F if any(((f in (None, k)) == (g in (None, k)))
                                                   for f in tuple(reached) for k in axes))
            require(reached == set(F), "disconnected sign graph")
        s = sparse(chosen, 9)
        require(match(s) == chosen, "missing sparse rule")
        sizes = Counter("".join(s["rows"]))
        require(sizes["0"] == 56 and sizes["1"] == 28, "pins")
        # Enumerate all Alice words with a compatible response in every anchor.
        words = [frozenset(w) for w in product(*(range(i, i+3) for i in range(0, 15, 3)))
                 if all(any(z.isdisjoint(w) for z in zeros[p]) for p in chosen)]
        cover = [z for z in sigs if all(not w.isdisjoint(z) for w in words)]
        missing = set(LABELS)-set(chosen)
        if len({k for k, t in missing}) == 1:
            k = next(iter(missing))[0]
            require(cover == [tuple(i for i in D if i != k)], "unexpected eligible ray")
        else:
            require(not cover, "unexpected extra response")
        stats[len(words), len(cover)] += 1
    require(stats == {(16, 0): 18, (29, 0): 9, (20, 1): 9}, "seven-input totals")
    require(match(control) is None, "veto on nine inputs")
    print("PASS seven anchors, all 36 subsets,", len(sigs), "candidate plane signatures,",
          dict(sorted(stats.items())), "(surviving words, eligible signatures)")


if __name__ == "__main__":
    replay()
