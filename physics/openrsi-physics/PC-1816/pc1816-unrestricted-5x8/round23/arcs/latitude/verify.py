"""Check the independent axial tilts on each of the equatorial rectangles."""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations_with_replacement, product
from math import gcd
import gzip
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SPEC = spec_from_file_location("equatorial_arcs", HERE.parent/"verify.py")
arcs = module_from_spec(SPEC)
SPEC.loader.exec_module(arcs)


def corners(anchor, sign, orientation, bounds, n):
    # The two latitude ratios have denominator n(n-1). All four column
    # matrices must have the same scale before forming the Bernstein controls.
    den = n*(n-1)
    cols = {}
    for i, angle in enumerate(bounds):
        t = orientation*min(1000*angle, 41422)
        for j, numerator in enumerate(((n-1)**2, n*n)):
            cols[i,j] = arcs.lift_columns([
                {anchor: (100000*den,0)},
                {1-anchor: (100000*numerator,-t*numerator),
                 2: (-sign*100000*den,-sign*t*den)}])
    return cols


def check_controls(h, qs):
    # Group all ordered pairs of the four corners by coordinatewise sums.
    controls = {}
    for left,right in combinations_with_replacement(qs,2):
        key = tuple(a+b for a,b in zip(left,right))
        gram = arcs.restrict(h,qs[left],qs[right])
        if left != right:
            gram = [[arcs.add(gram[i][j],arcs.conj(gram[j][i])) for j in range(12)]
                    for i in range(12)]
        if key in controls:
            gram = [[arcs.add(a,b) for a,b in zip(old,new)]
                    for old,new in zip(controls[key],gram)]
        controls[key] = gram
    arcs.require(set(controls) == set(product(range(3),repeat=2)), "nine bivariate controls")
    for gram in controls.values():
        # Positive integer rescaling reduces the cost of the exact minors.
        g = gcd(*(v for row in gram for z in row for v in z))
        arcs.require(g > 0, "nonzero control")
        arcs.positive([[(a//g,b//g) for a,b in row] for row in gram])


def run(path, n, shifts):
    bounds = arcs.verify(path)
    with gzip.open(path, "rt") as f:
        data = json.load(f)
    arcs.require(type(n) is int and 2 <= n <= 15000, "latitude bracket")
    hs = [arcs.hermitian(row,18) for row in data["H"]]
    arcs.require(len(shifts) == len(hs) and all(type(x) is int and x>=0 for x in shifts),
                 "positive identity shifts")
    for h,modes,pad in zip(hs,data["modes"],shifts):
        for i in range(18):
            h[i][i] = arcs.add(h[i][i],(pad,0))
        for anchor,mode in enumerate(modes):
            if mode == 0:
                continue  # The nominal anchor stays fixed and padding is nonnegative.
            for sign,orientation in ((1,-1),(1 if mode==1 else -1,1)):
                qs = corners(anchor,sign,orientation,bounds[anchor],n)
                check_controls(h,qs)
    m = arcs.hermitian(data["M"],9)
    arcs.positive(arcs.averaged_difference(hs,m,data["swap"]))
    return bounds


def main():
    pads = json.loads((HERE/"shifts.json").read_bytes())
    files = sorted((HERE.parent/"certificates").glob("*.json.gz"))
    arcs.require(set(pads) == {p.name for p in files}, "latitude data on every rectangle")
    arcs.require(141422**2 > 2*100000**2, "physical endpoint clipping")
    rectangles = []
    for p in files:
        n,shifts = pads[p.name]
        a,b = run(p,n,shifts)
        rectangles.extend(((a,b,n),(b,a,n)))
        print(f"PASS {p.name} ratio interval [{n-1}/{n},{n}/{n-1}]",flush=True)
    for limit, expected in [(200,325),(500,1283),(1000,1729),(2000,1761),(15000,1764)]:
        covered = sum(any(a <= i < b and c <= j < d and n <= limit
                          for (a,b),(c,d),n in rectangles) for i,j in product(range(42),repeat=2))
        arcs.require(covered == expected, "quantitative latitude coverage")
    arcs.require(covered == 42**2, "entire physical angular square")
    print(f"PASS all {covered} angular cells, every independent ratio in [14999/15000,15000/14999].")


if __name__ == "__main__":
    main()
