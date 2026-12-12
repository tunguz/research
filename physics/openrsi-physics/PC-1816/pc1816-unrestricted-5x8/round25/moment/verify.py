"""Exact two-copy moment tests for signed azimuths and independent companion tilts."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import gzip
import json

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("round24_tilted", HERE.parents[1] / "round24/tilted/verify.py")
tilted = module_from_spec(spec)
spec.loader.exec_module(tilted)
arcs, latitude = tilted.arcs, tilted.latitude
input_spec = spec_from_file_location("round24_band", HERE.parents[1] / "round24/band/verify.py")
band = module_from_spec(input_spec)
input_spec.loader.exec_module(band)
BASES = ((0, 2, 3), (0, 4, 5), (1, 6, 7), (1, 8, 9))


def subtract(u, v):
    return (u[0] - v[0], u[1] - v[1])


def lifted_moment(m, left, right):
    a, b, j = left
    c, d, k = right
    result = arcs.ZERO
    for i, p in {(a, b), (b, a)}:
        for l, q in {(c, d), (d, c)}:
            if i == l:
                result = arcs.add(result, m[3*p+j][3*q+k])
    return result


def certify_slot(h, anchor, branch, angle, ratio, sign, flipped):
    # Subdivide a failed Bernstein test; the two child intervals cover their parent.
    try:
        columns = tilted.support_corners(anchor, branch, angle, ratio, sign, flipped)
        latitude.check_controls(h, columns)
    except ValueError:
        dims = [angle, ratio]
        dim = max(range(2), key=lambda i: dims[i][1]-dims[i][0])
        lo, hi = dims[dim]
        if hi-lo <= 1:
            raise
        mid = (hi+lo)//2
        for child in ([lo,mid], [mid,hi]):
            cell = dims.copy()
            cell[dim] = child
            certify_slot(h, anchor, branch, *cell, sign, flipped)


def verify(data, ratios, angles, hand, stability=0):
    forms = [arcs.hermitian(row, 18) for row in data["H"]]
    m = arcs.hermitian(data["M"], 9)
    corrections = data.get("J", [None]*len(forms))
    krows = data.get("K", [None]*len(forms))
    arcs.require(len(krows) == len(forms), "input correction count")
    words = data["words"]
    opposed = data.get("frame") == "opposed"
    arcs.require(hand == data["hand"] and hand in (-1, 1), "relative orientation")
    if opposed:
        arcs.require(all(y == 0 for h in forms for row in h for _, y in row),
                     "each opposed slot can independently reverse its angle")
    arcs.require(len(forms) == len(words) == len(corrections) and forms, "word count")
    arcs.require(len(ratios) == 4 and len(angles) == 2 and
                 all(tilted.interval(interval) for interval in [*ratios, *angles]), "closed domain")
    for w, h, jraw, kraw in zip(words, forms, corrections, krows):
        arcs.require(all(type(i) is int and 0 <= i <= 9 for i in w)
                     and all(set(w).intersection(b) for b in BASES), "partial word")
        net = h
        if jraw is not None:
            jmat = arcs.hermitian(jraw, 18)
            arcs.positive(jmat)
            net = [[subtract(h[i][l], jmat[3*(i//3)+l%3][3*(l//3)+i%3])
                    for l in range(18)] for i in range(18)]
        if kraw is not None:
            kmat = arcs.hermitian(kraw, 18)
            arcs.positive(kmat)
            pulled = band.input_ppt_pullback(kmat)
            net = [[subtract(x, y) for x, y in zip(hrow, prow)]
                   for hrow, prow in zip(net, pulled)]
        arcs.positive(arcs.restrict(net, arcs.kernel_columns()))
        for i in w:
            if i < 2:
                arcs.positive(arcs.restrict(h, arcs.anchor_columns(i)))
            else:
                slot = (i-2)//2
                anchor = slot//2
                sign = (-1 if slot%2 == 0 else 1)*(hand if anchor else 1)
                certify_slot(h, anchor, 1+i%2, angles[anchor], ratios[slot],
                             sign, opposed and slot%2 == 1)
    residual = []
    for i, left in enumerate(arcs.COORDS):
        row = []
        for j, right in enumerate(arcs.COORDS):
            value = lifted_moment(m, left, right)
            for h in forms:
                value = subtract(value, h[i][j])
            row.append(value)
        residual.append(row)
    if stability:
        # The absolute Gaussian row-sum bound dominates each operator norm.
        cost = 2*sum(max(sum(abs(x)+abs(y) for x,y in row) for row in h) for h in forms)
        residual = [[(stability*x - (cost if i == j else 0), stability*y)
                     for j,(x,y) in enumerate(row)] for i,row in enumerate(residual)]
    arcs.positive(residual)
    trace = []
    for i in range(3):
        row = []
        for j in range(3):
            value = arcs.ZERO
            for k in range(3):
                value = subtract(value, m[3*k+i][3*k+j])
            row.append(value)
        trace.append(row)
    arcs.positive(trace)


def load(path):
    with gzip.open(path, "rt") as file:
        return json.load(file)


# All intervals are in hundredths. Each pair of slope intervals is for the
# smaller and larger slope in a plane, with no ordering between the planes.
OPPOSED = {
    "opposed_mixed": ([[37,43], [87,93], [47,53], [72,78]], [0,10], 1300000),
    "opposed_edges": ([[40,45], [85,95], [52,55], [70,80]], [0,5], 1500000),
    "opposed_55_60": ([[55,60], [75,80]]*2, [0,5], 150000),
    "opposed_60_65": ([[60,65], [70,75]]*2, [0,12], 150000),
    "opposed_65_68": ([[65,68], [68,71]]*2, [0,10], 150000),
}


def main():
    for name, (ratios, angle, denominator) in OPPOSED.items():
        data = load(HERE / "certificates" / f"{name}.json.gz")
        angles = [angle]*2
        arcs.require(data["frame"] == "opposed" and data["ratios"] == ratios
                     and data["angles"] == angles, "stated opposed sector")
        verify(data, ratios, angles, 1, stability=denominator)
        if name == "opposed_edges":
            extra = [[40,45], [85,95], [45,46], [70,80]]
            arcs.require(data["alternative"] == extra, "second slope rectangle")
            verify(data, extra, angles, 1, stability=denominator)
        print(f"PASS {name}, {len(data['words'])} two-copy forms, "
              f"both opposed-angle parameters in [{angle[0]}/100,{angle[1]}/100], "
              f"matched projector radius 1/{denominator}.", flush=True)


if __name__ == "__main__":
    main()
