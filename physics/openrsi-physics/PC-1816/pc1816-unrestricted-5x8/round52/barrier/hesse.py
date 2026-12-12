"""Exact all-blocked four-word tensor for the four Hesse Bob bases."""
from collections import Counter
from itertools import combinations, product

# Basis rays 0..11 and SIC rays 12..20 as listed in HESSE.md.
SEEDS = (
    (154, (0, 1, 18, 19)),
    (192, (0, 3, 13, 15)),
    (172, (0, 12, 13, 14)),
    (657, (0, 1, 3, 19)),
    (546, (0, 3, 6, 14)),
    (1104, (0, 15, 16, 18)),
    (172, (0, 1, 12, 15)),
)
MASS = 2997


def require(condition):
    if not condition:
        raise ArithmeticError("failed Hesse tensor check")


# Exact arithmetic in Z[omega], where omega^2=-1-omega.
def mul(a, b):
    p, q = a
    r, s = b
    return (p*r-q*s, p*s+q*r-q*s)


def conj(a):
    return (a[0]-a[1], -a[1])


def dot(u, v):
    terms = [mul(conj(a), b) for a, b in zip(u, v)]
    return tuple(map(sum, zip(*terms)))


def overlap2(u, v):
    a = dot(u, v)
    n, m = dot(u, u), dot(v, v)
    require(n[1] == m[1] == 0 and n[0] > 0 and m[0] > 0)
    return mul(a, conj(a))[0], n[0]*m[0]


def geometry():
    z, o, w, w2 = (0, 0), (1, 0), (0, 1), (-1, -1)
    roots = [o, w, w2]
    rays = [tuple(o if j == i else z for j in range(3)) for i in range(3)]
    for k, j in product(range(3), repeat=2):
        rays.append((o, roots[j], roots[(k-j) % 3]))
    for a, b in product(range(3), repeat=2):
        v = (z, o, mul((-1, 0), roots[b]))
        rays.append(tuple(v[(j-a) % 3] for j in range(3)))
    for i, j in combinations(range(21), 2):
        n, d = overlap2(rays[i], rays[j])
        if j < 12:
            require(n == 0 if i//3 == j//3 else 3*n == d)
        elif i < 12:
            require(n == 0 or 2*n == d)
        else:
            require(4*n == d)
    lines = [frozenset(j for j in range(9) if dot(v, rays[12+j]) == z)
             for v in rays[:12]]
    require(len(set(lines)) == 12 and all(len(line) == 3 for line in lines))
    # Coefficient vectors in the SIC projector basis, scaled by 3.
    coeff = [[-1 if j in line else 1 for j in range(9)] for line in lines]
    coeff += [[3*int(i == j) for j in range(9)] for i in range(9)]
    return lines, coeff


def affine_maps(lines):
    line_id = {v: i for i, v in enumerate(lines)}
    for a, b, c, d, e, f in product(range(3), repeat=6):
        if (a*d-b*c) % 3 == 0:
            continue
        p = [3*((a*i+b*j+e) % 3) + (c*i+d*j+f) % 3
             for i, j in product(range(3), repeat=2)]
        require(sorted(p) == list(range(9)))
        images = [line_id[frozenset(p[j] for j in v)] for v in lines]
        yield images + [12+j for j in p]


def verify():
    lines, coeff = geometry()
    require(sum(w for w, t in SEEDS) == MASS and all(w > 0 for w, t in SEEDS))
    tensor = Counter()
    count = 0
    # Evaluate each affine image directly and combine all coefficients
    # related by position permutations before comparing to the target.
    for q in affine_maps(lines):
        count += 1
        for weight, t in SEEDS:
            word = [q[i] for i in t]
            require(len(set(word)) == 4)
            def zero(i, j):
                if j < 12:
                    return i//3 == j//3 and i != j
                return j-12 in lines[i]
            require(any(all(any(zero(i, j) for j in word) for i in range(k, k+3))
                        for k in range(0, 12, 3)))
            columns = [[(i, x) for i, x in enumerate(coeff[v]) if x] for v in word]
            for (i, a), (j, b), (k, c), (l, d) in product(*columns):
                tensor[tuple(sorted((i, j, k, l)))] += weight*a*b*c*d
    require(count == 432)
    target = Counter(tuple(sorted(v)) for v in product(range(9), repeat=4))
    require(len(target) == 495 and set(tensor) == set(target))
    require(all(tensor[k] * 9**4 == n*MASS*count*3**4 for k, n in target.items()))
    print("PASS 7 seeds, 432 affine maps, 3024 blocked quadruples before position permutations")
    print("PASS 495 symmetrized coefficients covering all 6561 SIC tensor entries")


if __name__ == "__main__":
    verify()
