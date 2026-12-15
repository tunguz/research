"""A regression test for all entries of the common-marginal Gram matrices."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import importlib.util

if not __debug__:
    raise RuntimeError("Enable assertions")
spec = importlib.util.spec_from_file_location(
    "moment", Path(__file__).resolve().parent / "../moments/verify.py"
)
moment = importlib.util.module_from_spec(spec)
spec.loader.exec_module(moment)


# Integer pairs represent a+b sqrt(-3).
def mul(z, w):
    x, y = z
    u, v = w
    return x*u-3*y*v, x*v+y*u


def dot(a, b, weights=(1, 1, 1)):
    vals = [mul((x*t, -y*t), z) for (x, y), z, t in zip(a, b, weights)]
    return tuple(map(sum, zip(*vals)))


def build():
    # One rotated basis plus three Fourier bases, with distinct Schmidt weights.
    groups = [[[(12, 0), (5, 0), (0, 0)], [(-5, 0), (12, 0), (0, 0)],
               [(0, 0), (0, 0), (13, 0)]]]
    phase = ((2, 0), (-1, 1), (-1, -1))
    for a in range(3):
        groups.append([[phase[(a*i*i+b*i) % 3] for i in range(3)] for b in range(3)])
    raw = (100, 102, 98)
    G = tuple(t*t for t in raw)
    N = sum(G)
    rays, norm, prob = {}, {}, {}
    for i, group in enumerate(groups):
        assert all(dot(a, b) == (0, 0) for a, b in combinations(group, 2))
        for j, p in enumerate(group):
            k = i, j
            rays[k] = [(x*t, y*t) for (x, y), t in zip(p, raw)]
            norm[k] = dot(rays[k], rays[k])[0]
            prob[k] = Q(norm[k], N*dot(p, p)[0])
        assert sum(prob[i, j] for j in range(3)) == 1
    return rays, norm, prob, G, N


rays, norm, prob, G, N = build()
weights = range(3)
slots = range(4)


@lru_cache(None)
def trace(*keys):
    z = (1, 0)
    for a, b in zip(keys, keys[1:] + keys[:1]):
        z = mul(z, dot(rays[a], rays[b]))
    return Q(z[0], prod(norm[k] for k in keys))


@lru_cache(None)
def edge(i, j):
    return 3*trace(i, j)-1


def features(x):
    t = tuple(9*trace(*(x[i] for i in slots if i != j)) for j in slots)
    w = []
    for j in (1, 2, 3):
        k, l = [a for a in (1, 2, 3) if a != j]
        w.append(27*trace(x[0], x[k], x[j], x[l]))
    return tuple(edge(i, j) for i, j in combinations(x, 2)) + t + tuple(w)


def bias(i):
    return Q(3*dot(rays[i], rays[i], G)[0], N*norm[i])-1


@lru_cache(None)
def diagonal(i, j):
    a = edge(i, j)
    scale = Q(9*dot(rays[j], rays[j], tuple(g*g for g in G))[0], N*N*norm[j])
    return a*a*scale - 2*bias(i)*a*(1+bias(j)) + bias(i)**2


@lru_cache(None)
def cross(i, j, k):
    z = mul(dot(rays[j], rays[k]), dot(rays[k], rays[j], G))
    t = Q(9*z[0], N*norm[j]*norm[k])
    return edge(i, j)*edge(i, k)*(t-1-bias(j)-bias(k))


def test():
    scale = (10**6, 12)
    bound = Q(209388, 10**6)
    # Independent evaluation of the conditional functions for every pinned pair.
    sample, rows = [], []
    repeated = marginal = count = 0
    for perm in permutations(slots):
        for i, j in product(weights, repeat=2):
            x, y = (perm[0], i), (perm[1], j)
            p = prob[x]*prob[y]/24
            a = edge(x, y)
            m = (bias(x)+bias(y))/2
            z = mul(dot(rays[x], rays[y]), dot(rays[y], rays[x], G))
            h = Q(9*z[0], N*norm[x]*norm[y]) - a - 1
            delta = 3*Q(9*z[1], N*norm[x]*norm[y])**2
            k = 0
            for q in perm[2:]:
                g = sum(prob[q, r]*edge(x, (q, r))*edge(y, (q, r)) for r in weights)
                k += g
                repeated += p*g**2/2
            vec = [a**j for j in range(5)] + [m*a**j for j in range(4)]
            vec += [h*a**j for j in range(3)] + [k]
            rows.append((p, vec, delta))
            for r, s in product(weights, repeat=2):
                others = ((perm[2], r), (perm[3], s))
                raw = features((x, y) + others)
                w = p*prob[others[0]]*prob[others[1]]
                marginal += w*(diagonal(x, y) + 2*cross(x, y, others[0]))/3
                sample.append((w, raw))
    assert sum(w for w, _ in sample) == 1

    @lru_cache(None)
    def evaluate(indices):
        return sum(w * prod(vals[i] for i in indices) for w, vals in sample)

    u, v = evaluate((0,)), evaluate((0, 0))
    assert 0 < u == 3*Q(sum(g*g for g in G), N*N)-1 < Q(3041, 10**6)
    assert marginal > repeated
    assert 0 < v < bound and 0 < repeated < v*v
    for label in (0, 1):
        for i in range(13):
            for j in range(i+1):
                pol = moment.entry(label, i, j, bound)
                computed = sum(k*evaluate(m) for m, k in pol.items()) / scale[label]
                gram = sum(p*vec[i]*vec[j] for p, vec, delta in rows)
                if 9 <= j <= i < 12:
                    gram += sum(p*delta*vec[i+j-18] for p, vec, delta in rows)
                if i == j == 12:
                    if label == 0:
                        gram += 2*(v*bound-repeated)
                    else:
                        gram += 2*(marginal-repeated)
                assert gram == computed, (i, j, gram, computed)
                count += 1
    assert count == 182
    print("PASS all 182 scaled entries on nonuniform complex data")


if __name__ == "__main__":
    test()
