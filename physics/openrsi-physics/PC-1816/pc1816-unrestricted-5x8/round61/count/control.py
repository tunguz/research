"""Independent brute-force counts on extremizers of both local inequalities."""
from itertools import combinations, product


def check(groups, scale, small, large, cross, mixed, bound):
    if not __debug__:
        raise RuntimeError("Enable assertion checks")
    masks = sum(groups, ())
    assert all(0 <= z < 32 and bin(z).count("1") <= 3 for z in masks)
    assert all(bin(a & b).count("1") <= 1 for a, b in combinations(masks, 2))
    score = scale * sum((a | b | c | d) == 31 for a, b, c, d in product(*groups))
    for i in range(5):
        d = [sum(z >> i & 1 for z in g) for g in groups]
        score -= small[d[0]] + sum(large[x] for x in d[1:])
        score -= mixed * d[0] * sum(d[1:])
        score -= cross * sum(x * y for x, y in combinations(d[1:], 2))
    assert score == bound, score
    print("PASS direct word count at local score", score)


check(
    ((28, 0, 0), (3, 1, 1, 0, 0), (1, 2, 2, 0, 0), (2, 2, 1, 0, 0)),
    100,
    [0, 0, 650],
    [0, 0, 420, 1312],
    72,
    92,
    3268,
)
check(
    ((5, 9, 17, 0), (6, 10, 18, 0), (3, 4, 8, 16), (28, 4, 8, 16)),
    62,
    [0, 0, 276, 993],
    [0, 0, 276, 993],
    36,
    36,
    1268,
)
