"""Four-input graph consequences of the common real basis test."""

from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def check(k):
    # Inputs 0,...,k-1 have no unit effect. The rest have one.
    # Only the first k need a unique real structure up to a scalar.
    good = 0
    best = -1
    least = 6
    for partition in product(range(k), repeat=k):
        if any(t > 1 + max(partition[:i], default=-1) for i, t in enumerate(partition)):
            continue
        classes = 1 + max(partition)
        for masks in product(range(1 << classes), repeat=4 - k):
            if classes == 1 and all(masks):
                continue  # a common real basis on all four inputs
            if any((a & b) and ((a & b) & ((a & b) - 1))
                   for i, a in enumerate(masks) for b in masks[:i]):
                continue  # distinct structures cannot agree on two unit inputs
            good += 1
            mixed = sum((m >> c) & 1 for m in masks for c in partition)
            # Seven triple hits require a mixed pair admitting a common basis.
            best = max(best, 6 * 6 + mixed)
            different = sum(c != d for i, c in enumerate(partition)
                            for d in partition[:i])
            least = min(least, different + k * (4 - k) - mixed)
    return good, best, least


if __name__ == "__main__":
    for k in range(1, 5):
        n, upper, lower = check(k)
        print(k, "inputs with no unit effect,", n, "cases, sum <=", upper,
              "nonreal pairs >=", lower)
        assert (n, upper, lower) == (
            (7, 38, 1), (18, 39, 2), (21, 39, 2), (14, 36, 3)
        )[k - 1]
