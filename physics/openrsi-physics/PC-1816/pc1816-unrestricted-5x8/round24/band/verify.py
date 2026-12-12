"""Exact bivariate second-moment certificates for four independent companion tilts."""
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
import gzip
import json

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("round23_latitude", HERE.parents[1]/"round23/arcs/latitude/verify.py")
latitude = module_from_spec(spec)
spec.loader.exec_module(latitude)
arcs = latitude.arcs


def check_population_cap():
    # In these directions every basis through either anchor contains that
    # anchor with squared overlap >=1/2 or contains the direction in its qubit plane.
    for i in range(3):
        for j in range(i, 3):
            squared = [Fraction(int(k == i) + int(k == j), 2) for k in range(3)]
            arcs.require(all(p == 0 or p >= Fraction(1, 2) for p in squared[:2]),
                         "coordinate or balanced-ray overlap")
    # Translate the previous cubic's factor 1-z/2-z^2 with z=(1-q)/q.
    # Both sides after multiplying by q^2 have degree two in q.
    for q in [Fraction(1,4), Fraction(1,2), Fraction(3,4)]:
        z = (1-q)/q
        arcs.require(2*q*q*(1-z/2-z*z) == q*q+3*q-2, "population cutoff")
    arcs.require(9*9 + 3*9*16 - 2*16**2 > 0, "rational coordinate cap")


def input_ppt_pullback(kmat):
    # E* ((E K E*) transposed on the first qutrit) E, using E's zero-one entries.
    indices = {abc: i for i, abc in enumerate(arcs.COORDS)}
    def value(u, v):
        a,b,j = u
        c,d,n = v
        ans = arcs.ZERO
        for alpha,beta in {(a,b),(b,a)}:
            for gamma,delta in {(c,d),(d,c)}:
                p = indices[(*sorted((gamma,beta)),j)]
                q = indices[(*sorted((alpha,delta)),n)]
                ans = arcs.add(ans, kmat[p][q])
        return ans
    return [[value(u,v) for v in arcs.COORDS] for u in arcs.COORDS]


def verify(path):
    with gzip.open(path, "rt") as f:
        data = json.load(f)
    bounds, n, modes = data["bounds"], data["n"], data["modes"]
    arcs.require(len(bounds) == 2 and all(
        len(b) == 2 and all(type(t) is int for t in b) and 0 <= b[0] <= b[1] <= 42
        for b in bounds), "angle intervals")
    arcs.require(type(n) is int and n >= 2, "symmetric tilt interval")
    arcs.require(data["swap"] is False and modes and all(
        len(w) == 2 and all(type(m) is int and 0 <= m <= 2 for m in w)
        for w in modes), "word modes")
    hs = [arcs.hermitian(triangle, 18) for triangle in data["H"]]
    m = arcs.hermitian(data["M"], 9)
    arcs.require(len(modes) == len(hs) and all(im == 0 for row in m for _, im in row),
                 "word count or real moment matrix")
    fifth = data.get("fifth_ppt")
    arcs.require(fifth is None or len(fifth) == len(hs), "one PPT correction per word")
    fifth_input = data.get("fifth_input_ppt")
    arcs.require(fifth_input is None or len(fifth_input) == len(hs), "one input correction per word")
    for idx, (word, h) in enumerate(zip(modes, hs)):
        on_kernel = h
        if fifth is not None:
            jmat = arcs.hermitian(fifth[idx], 18)
            arcs.positive(jmat)
            # Indices are (symmetric pair, output coordinate).
            def corrected(i, j):
                a, b = divmod(i, 3)
                c, d = divmod(j, 3)
                x, y = jmat[3*a+d][3*c+b]
                return arcs.add(h[i][j], (-x, -y))
            on_kernel = [[corrected(i,j) for j in range(18)] for i in range(18)]
        if fifth_input is not None:
            kmat = arcs.hermitian(fifth_input[idx], 18)
            arcs.positive(kmat)
            term = input_ppt_pullback(kmat)
            on_kernel = [[arcs.add(x, (-y[0],-y[1])) for x,y in zip(hr,tr)]
                         for hr,tr in zip(on_kernel,term)]
        arcs.positive(arcs.restrict(on_kernel, arcs.kernel_columns()))
        for anchor, mode in enumerate(word):
            if mode == 0:
                arcs.positive(arcs.restrict(h, arcs.anchor_columns(anchor)))
                continue
            for sign, orientation in [(1, -1), (1 if mode == 1 else -1, 1)]:
                columns = latitude.corners(anchor, sign, orientation, bounds[anchor], n)
                latitude.check_controls(h, columns)
    arcs.positive(arcs.averaged_difference(hs, m, False))
    pops = [sum(m[3*i+j][3*i+j][0] for i in range(3)) for j in range(3)]
    if data.get("marginal_cap", False):
        arcs.require(all(9*pops[i] + 7*pops[j] < 0
                         for i,j in product(range(3),repeat=2) if i != j), "six marginal vertices")
    else:
        arcs.require(max(pops) < 0, "three marginal vertices")
    return bounds, n


def main():
    check_population_cap()
    arcs.require(141422**2 > 2*100000**2 and 141**2 < 2*100**2, "physical chart endpoints")
    cells = {}
    files = sorted((HERE/"certificates").glob("*.json.gz"))
    for path in files:
        (a,b), n = verify(path)
        for i,j in product(range(*a), range(*b)):
            for cell in [(i,j),(j,i)]:
                cells[cell] = min(cells.get(cell,n),n)
        print(f"PASS {a} x {b} with ratios [{n-1}/{n},{n}/{n-1}]", flush=True)
    arcs.require(len(cells) == 42**2, "full angular square")
    targets = {3: 25, 4: 400, 7: 1511, 8: 1667, 10: 1764}
    arcs.require(all(sum(v <= n for v in cells.values()) >= count for n,count in targets.items()),
                 "promised tilt coverage")
    for n in sorted(set(cells.values())):
        print(f"{sum(v <= n for v in cells.values())} cells certified for ratios [{n-1}/{n},{n}/{n-1}]")
    print(f"PASS {len(files)} exact certificates covering all {len(cells)} angular cells.")


if __name__ == "__main__":
    main()
