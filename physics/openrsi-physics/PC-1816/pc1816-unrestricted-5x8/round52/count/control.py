"""Direct score check on a maximizing local system. No representability is assumed."""
from itertools import combinations, product

groups = ((3, 6, 10, 18, 0), (17, 20, 24, 0, 16), (9, 12, 1, 8, 8), (5, 1, 1, 4, 4))
size = lambda a: bin(a).count("1")
assert all(size(a & b) <= 1 for a, b in combinations(sum(groups, ()), 2))
within = cross = imbalance = 0
for index, group in enumerate(groups):
    degrees = [sum(a >> j & 1 for a in group) for j in range(5)]
    assert max(degrees) <= 4 and max(map(size, group)) <= 4
    if sum(degrees) >= 5:
        imbalance += degrees.count(4) - sum(size(a) == 4 for a in group)
    within += sum(size(a & b) for a, b in combinations(group, 2))
    cross += sum(size(a & b) for a, b in product(group, sum(groups[:index], ())))
covered = sum((a | b | c | d) == 31 for a, b, c, d in product(*groups))
assert (covered, within, cross, imbalance) == (245, 25, 42, 3)
assert 10 * covered - 41 * within - 8 * cross - 80 * imbalance == 849
print("PASS 625-word control for the local maximum of 849")
