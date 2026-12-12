"""Print the Round 39 SVG. Only the illustration uses floating point."""
from fractions import Fraction as F
from math import atan2
from region import BASE, CENTER, DET, ERROR, RADIUS, inside, spectrum, vertices

OLD = tuple(map(F, (5,6,10)))


def around(p, center):
    return atan2(p[2]-center[2], p[0]-center[0])


def boundary(base, center):
    """Fix one normalized endpoint and solve the determinant for the third."""
    points = set()
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        for sign in (-1, 1):
            x = list(base)
            x[i] += sign*ERROR
            product = DET/x[i]
            lo = max(base[j]-ERROR, product/(base[k]+ERROR))
            hi = min(base[j]+ERROR, product/(base[k]-ERROR))
            if lo >= hi:
                raise ArithmeticError("empty side")
            for n in range(33):
                x[j] = lo+(hi-lo)*n/32
                x[k] = product/x[j]
                if not inside(x, base):
                    raise ArithmeticError("invalid normalized boundary")
                points.add(spectrum(x))
    return sorted(points, key=lambda p: around(p, center))


def render():
    current = boundary(BASE, CENTER)
    earlier = boundary(OLD, spectrum(OLD))
    ring = sorted(vertices(RADIUS), key=lambda p: around(p, CENTER))

    def main(p):
        return 387+90000*(p[0]-CENTER[0]), 337-90000*(p[2]-CENTER[2])

    def inset(p):
        return 763+6000*(p[0]-F(23,100)), 592-6000*(p[2]-F(45,100))

    def polygon(points, xy, style):
        text = " ".join("%.2f,%.2f" % xy(p) for p in points)
        print(f'<polygon points="{text}" {style} stroke-linejoin="round"/>')

    print("""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1080 700" width="1080" height="700">
<title>Perpendicular type 3 · Round 39 spectral exclusion</title>
<desc>Ordered trace-one eigenvalue shifts around (12, 13, 21) / 46. The closed determinant-normalized region contains the dashed hexagon of radius 1/568. The inset shows the separate Round 37 exclusion.</desc>
<rect width="1080" height="700" fill="#fbfbfa"/>
<g font-family="Helvetica,Arial,sans-serif" fill="#152f3c">
<text x="48" y="50" font-weight="bold" font-size="28">Perpendicular type 3 · All eigenbases</text>
<text x="48" y="82" font-size="17">Trace-one eigenvalue shifts from (12, 13, 21) / 46 in thousandths</text>""")
    blue = 'fill="#cbdff6" stroke="#437ab1"'
    polygon(current, main, blue+' stroke-width="2.4"')
    polygon(ring, main, 'fill="#a2dbcf" stroke="#146a60" stroke-width="2.4" stroke-dasharray="7 5"')
    for i in range(-3, 4):
        x, y = 387+90*i, 337-90*i
        opacity = ".39" if i == 0 else ".16"
        print(f'<path d="M{x} 110 V564" stroke="#58747d" opacity="{opacity}"/>')
        print(f'<text x="{x}" y="591" text-anchor="middle" font-size="16">{i}</text>')
        if abs(i) < 3:
            print(f'<path d="M103 {y} H671" stroke="#58747d" opacity="{opacity}"/>')
            print(f'<text x="87" y="{y+5}" text-anchor="end" font-size="16">{i}</text>')
    print("""<circle cx="387" cy="337" r="5" fill="#152f3c"/>
<text x="387" y="627" font-size="18" text-anchor="middle">Smallest eigenvalue shift</text>
<text transform="translate(42 337) rotate(-90)" text-anchor="middle" font-size="18">Largest eigenvalue shift</text>
<g transform="translate(716 130)">
<rect width="20" height="18" fill="#cbdff6" stroke="#437ab1" stroke-width="1.6"/>
<text x="34" y="15" font-size="18" font-weight="bold">Round 39 exclusion</text>
<text x="34" y="40" font-size="15">Normalized error at most 1/20</text>
<rect y="75" width="20" height="18" fill="#a2dbcf" stroke="#146a60" stroke-width="1.6" stroke-dasharray="5 3"/>
<text x="34" y="90" font-size="18" font-weight="bold">Trace-one radius 1/568</text>
<text x="34" y="115" font-size="15">All three shifts stay within this limit.</text>
<circle cx="10" cy="155" r="5" fill="#152f3c"/>
<text x="34" y="161" font-size="16">Center at (12, 13, 21) / 46</text>
<path d="M0 197 H314" stroke="#a8b9bc"/>
<text y="236" font-size="17" font-weight="bold">Trace-one spectra</text>
<text y="260" font-size="15">Same axes with absolute values</text>
</g>""")
    for i in range(5):
        x = 763+60*i
        print(f'<path d="M{x} 412 V592" stroke="#58747d" opacity=".2"/>')
        print(f'<text x="{x}" y="614" text-anchor="middle" font-size="14">{(23+i)/100:.2f}</text>')
        if i < 4:
            y = 592-60*i
            print(f'<path d="M763 {y} H1003" stroke="#58747d" opacity=".2"/>')
            print(f'<text x="750" y="{y+5}" text-anchor="end" font-size="14">{(45+i)/100:.2f}</text>')
    polygon(earlier, inset, 'fill="#be729b" stroke="#7f2c5c" stroke-width="1.6"')
    polygon(current, inset, blue+' stroke-width="1.6"')
    print("""<text x="838" y="449" font-size="15" font-weight="bold" fill="#7f2c5c">Round 37</text>
<text x="905" y="560" text-anchor="end" font-size="15" font-weight="bold" fill="#305f90">Round 39</text>
<text x="48" y="671" font-size="15">The middle eigenvalue shift equals minus the sum of the two plotted shifts. Both shaded regions include their boundaries.</text>
</g></svg>""")


if __name__ == "__main__":
    render()
