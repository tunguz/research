"""Check the reflection and outcome matches in the five-setting example."""
from itertools import combinations

# Vectors have Gaussian integer entries; no normalization is needed for rays.
BASES = (
    ((1,0,0), (0,2,1), (0,1,-2)),
    ((1,0,0), (0,2,-1), (0,1,2)),
    ((0,1,0), (1,0,1), (1,0,-1)),
    ((0,1,0), (1,0,1j), (1,0,-1j)),
    ((3,4,0), (4,-3,5), (4,-3,-5)),
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def parts(z):
    return int(z.real), int(z.imag)


def multiply(a, b):
    ar,ai = a
    br,bi = b
    return ar*br-ai*bi, ar*bi+ai*br


def inner(a, b):
    terms = [multiply((x,-y), parts(other)) for (x,y),other in zip(map(parts,a),b)]
    return tuple(map(sum, zip(*terms)))


def same_ray(a, b):
    re,im = inner(a,b)
    return re*re+im*im == inner(a,a)[0]*inner(b,b)[0]


def main():
    for basis in BASES:
        require(all(inner(a,a)[0] > 0 for a in basis), "nonzero vector")
        require(all(inner(a,b) == (0,0) for a,b in combinations(basis,2)), "orthogonal rays")
    for i, j in enumerate((1,0,2,3,4)):
        for x,y,z in BASES[i]:
            require(any(same_ray((x,y,-z), ray) for ray in BASES[j]), "reflected basis match")
    print("PASS reflection permutes all five bases of the mixed-tilt example.")


if __name__ == "__main__":
    main()
