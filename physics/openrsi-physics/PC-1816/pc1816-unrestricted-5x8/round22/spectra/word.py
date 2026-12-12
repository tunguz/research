"""A single surviving word for every diagonal marginal at the spectrum-test geometry."""
import json
from pathlib import Path

from verify import BASES, add, conj, inner, multiply, norm, require

WORD = (2, 5, 1, 1, 11)
H = (
    ((-1, 0), (-1, 7), (-5, -7)),
    ((-1, -7), (-1, 0), (6, -5)),
    ((-5, 7), (6, 5), (-1, 0)),
)


def image(v):
    return [add(add(multiply(row[0], v[0]), multiply(row[1], v[1])),
                multiply(row[2], v[2])) for row in H]


def main():
    rays = json.loads(Path(__file__).with_name("example.json").read_bytes())["rays"]
    require(all(H[i][i] == (-1, 0) for i in range(3)), "trace pairing in marginal frame")
    require(all(H[i][j] == conj(H[j][i]) for i in range(3) for j in range(3)), "Hermitian form")
    for basis, selected in zip(BASES, WORD):
        require(selected in basis, "word membership")
        a, b = [rays[j] for j in basis if j != selected]
        ray = rays[selected]
        require(all(inner(v,v)[0] > 0 for v in (a,b,ray))
                and inner(a,b) == inner(a,ray) == inner(b,ray) == (0,0), "orthogonal basis")
        ha, hb = image(a), image(b)
        aa, bb, ab = inner(a,ha), inner(b,hb), inner(a,hb)
        require(aa[1] == bb[1] == 0 and aa[0] > 0 and aa[0]*bb[0] > norm(ab),
                "strict positivity on selected perpendicular plane")
    print("Word (2,5,1,1,11) survives for the entire candidate flag simplex: tr(HG) = -1.")


if __name__ == "__main__":
    main()
