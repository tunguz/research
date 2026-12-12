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
<desc>Two projected regions in the trace-one eigenvalue simplex. The teal inner region holds for every eigenbasis. The blue outer region requires k at least 3/5.</desc>
<rect width="990" height="645" fill="#fafbf9"/>
<g font-family="Helvetica, Arial, sans-serif" fill="#142937">
<text x="44" y="44" font-size="25" font-weight="bold">Perpendicular type 3</text>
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
    print("""<circle cx="390" cy="324" r="5" fill="#142937"/>
<g transform="translate(698,170)">
<rect width="18" height="18" fill="#41b6a0" stroke="#146e63"/>
<text x="31" y="15" font-size="18" font-weight="bold">Every eigenbasis</text>
<text x="31" y="43" font-size="15">Includes radius 1/1402</text>
<rect y="86" width="18" height="18" fill="#cbdff6" stroke="#437ab1"/>
<text x="31" y="101" font-size="18" font-weight="bold">With k ≥ 3/5</text>
<text x="31" y="129" font-size="15">Includes radius 1/562</text>
<circle cx="9" cy="183" r="5" fill="#142937"/>
<text x="31" y="188" font-size="16">Round 35 spectrum</text>
<path d="M0 225 H247" stroke="#aab8bf"/>
<text y="256" font-size="15">The largest eigenvalue shift</text>
<text y="278" font-size="15">is minus the sum of the other</text>
<text y="300" font-size="15">two shifts.</text>
</g></g></svg>""")


def main():
    parser = argparse.ArgumentParser(description="Test the two Round 36 spectral regions.")
    parser.add_argument("--svg", action="store_true", help="print the region illustration")
    parser.add_argument("weights", nargs="*", help="three positive eigenvalues or proportional weights")
    args = parser.parse_args()
    if args.svg:
        svg()
        return
    try:
        x = sorted(map(F, args.weights))
        full = inside(x, 50)
    except (ValueError, ZeroDivisionError):
        parser.error("supply three positive integers, decimals or fractions")
    print("Trace-one spectrum", *(v/sum(x) for v in x))
    if full:
        print("Round 36 excludes perpendicular type 3 for every eigenbasis.")
    elif inside(x, 20):
        print("Round 36 excludes perpendicular type 3 when reference k >= 3/5.")
    else:
        print("Outside both Round 36 spectral certificates. No conclusion.")


if __name__ == "__main__":
    main()
