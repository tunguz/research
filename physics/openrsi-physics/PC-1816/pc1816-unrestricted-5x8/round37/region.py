"""Exact spectrum membership, with a separate SVG illustration mode."""
import argparse
from fractions import Fraction as F
from math import atan2, prod
from spectra import BASE, DET, TOTAL


def inside(values, denominator):
    """Input is any positive proportional triple, in any order."""
    x = sorted(map(F, values))
    if len(x) != 3 or x[0] <= 0:
        raise ValueError("expected three positive weights")
    e = F(1, denominator)
    return all((c-e)**3 * prod(x) <= DET * y**3 <= (c+e)**3 * prod(x)
               for c, y in zip(BASE, x))


def boundary(denominator):
    """Parameterize each of the six sides of the normalized box.

    On the product surface, fix one endpoint, vary a second eigenvalue,
    and solve for the third. Only the SVG rendering uses floating point.
    """
    e = F(1, denominator)
    points = []
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        for sign in (-1, 1):
            x = list(BASE)
            x[i] += sign*e
            p = DET/x[i]
            lo = max(BASE[j]-e, p/(BASE[k]+e))
            hi = min(BASE[j]+e, p/(BASE[k]-e))
            for n in range(33):
                x[j] = lo+(hi-lo)*n/32
                x[k] = p/x[j]
                if not inside(x, denominator):
                    raise ArithmeticError("invalid boundary")
                points.append([1000*(x[t]/sum(x)-F(BASE[t],TOTAL)) for t in (0,1)])
    return sorted(points, key=lambda pt: atan2(pt[1], pt[0]))


def svg():
    # Print an illustration to stdout. All membership decisions are separate.
    def xy(x, y):
        return f"{390+86*float(x):.2f},{324-86*float(y):.2f}"

    print("""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 990 645" width="990" height="645">
<title>Certified spectra for perpendicular type 3</title>
<desc>All shaded spectra are excluded for every eigenbasis. Dashed lines bound the trace-one radius of 1/562. The smaller region shows the previous uniform exclusion.</desc>
<rect width="990" height="645" fill="#fafbf9"/>
<g font-family="Helvetica, Arial, sans-serif" fill="#142937">
<text x="44" y="44" font-size="25" font-weight="bold">Perpendicular type 3 · All eigenbases</text>
<text x="44" y="72" font-size="16">Eigenvalue shifts from (5, 6, 10) / 21 in thousandths</text>""")
    for i in range(-3, 4):
        x, y = 390+86*i, 324-86*i
        color = "#9eaeb3" if i == 0 else "#d6dfe0"
        print(f'<path d="M{x} 89 V558 M109 {y} H666" stroke="{color}"/>'
              if abs(i)<3 else f'<path d="M{x} 89 V558" stroke="{color}"/>')
        print(f'<text x="{x}" y="581" font-size="15" text-anchor="middle">{i}</text>')
        if abs(i)<3:
            print(f'<text x="93" y="{y+5}" font-size="15" text-anchor="end">{i}</text>')
    print('<text x="390" y="613" text-anchor="middle" font-size="18">Smallest eigenvalue shift</text>')
    print('<text transform="translate(50 324) rotate(-90)" text-anchor="middle" font-size="18">Middle eigenvalue shift</text>')
    for d, fill, edge in [(20, "#cbdff6", "#437ab1"), (50, "#41b6a0", "#146e63")]:
        pts = " ".join(xy(*p) for p in boundary(d))
        print(f'<polygon points="{pts}" fill="{fill}" fill-opacity=".83" stroke="{edge}" stroke-width="2.5"/>')
    r = F(1000, 562)
    ring = [(r,0), (r,-r), (0,-r), (-r,0), (-r,r), (0,r)]
    pts = " ".join(xy(*p) for p in ring)
    print(f'<polygon points="{pts}" fill="none" stroke="#1c4260" stroke-width="2" stroke-dasharray="7 5"/>')
    print("""<circle cx="390" cy="324" r="5" fill="#142937"/>
<g transform="translate(694,155)">
<rect width="18" height="18" fill="#cbdff6" stroke="#437ab1"/>
<text x="31" y="15" font-size="18" font-weight="bold">Round 37</text>
<text x="31" y="39" font-size="15">Normalized error ≤ 1/20</text>
<path d="M0 82 H23" stroke="#1c4260" stroke-width="2.5" stroke-dasharray="7 4"/>
<text x="31" y="87" font-size="17">Trace-one radius 1/562</text>
<rect y="122" width="18" height="18" fill="#41b6a0" stroke="#146e63"/>
<text x="31" y="137" font-size="18" font-weight="bold">Round 36</text>
<text x="31" y="161" font-size="15">Normalized error ≤ 1/50</text>
<circle cx="9" cy="205" r="5" fill="#142937"/>
<text x="31" y="210" font-size="16">Round 35 spectrum</text>
<path d="M0 245 H247" stroke="#aab8bf"/>
<text y="276" font-size="15">The largest eigenvalue shift</text>
<text y="298" font-size="15">is minus the sum of the other</text>
<text y="320" font-size="15">two shifts.</text>
</g></g></svg>""")


def main():
    parser = argparse.ArgumentParser(description="Test the Round 37 uniform spectral region.")
    parser.add_argument("--svg", action="store_true", help="print the region illustration")
    parser.add_argument("weights", nargs="*", help="three positive eigenvalues or proportional weights")
    args = parser.parse_args()
    if args.svg:
        svg()
        return
    try:
        x = sorted(map(F, args.weights))
        full = inside(x, 20)
    except (ValueError, ZeroDivisionError):
        parser.error("supply three positive integers, decimals or fractions")
    print("Trace-one spectrum", *(v/sum(x) for v in x))
    if full:
        print("Round 37 excludes perpendicular type 3 for every eigenbasis.")
    else:
        print("Outside the Round 37 region. No conclusion.")


if __name__ == "__main__":
    main()
