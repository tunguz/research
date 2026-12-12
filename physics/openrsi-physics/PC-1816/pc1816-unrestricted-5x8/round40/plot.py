"""Print the Round 40 SVG. Only the illustration uses floating point."""
from fractions import Fraction as F
from math import atan2, isqrt
from region import (BASE, CENTER, DET, ERROR, GAP, H_MIN, H_MAX, RADIUS,
                    inside, inside_box, spectrum, vertices)

R37 = tuple(map(F, (5,6,10)))
R39 = tuple(F(n, 100) for n in (541,586,947))


def around(p, center):
    return atan2(p[2]-center[2], p[0]-center[0])


def box_boundary(base, center):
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
                if not inside_box(x, base):
                    raise ArithmeticError("invalid normalized boundary")
                points.add(spectrum(x))
    return sorted(points, key=lambda p: around(p, center))


def boundary():
    """Sample the four sides in (H, M-L) using interior rational points."""
    def sample(h, gap):
        # L = (sqrt(1200/H + gap^2) - gap)/2. Increasing L at fixed
        # H decreases M-L. At zero gap we instead round L downward.
        q = 10**12
        l = (F(isqrt((4*DET/h+gap**2)*q*q//1)+int(gap > 0), q)-gap)/2
        p = spectrum((l, DET/(h*l), h))
        if not inside(p):
            raise ArithmeticError("point outside the strip")
        return p

    corners = [(H_MIN, GAP), (H_MIN, F(0)), (H_MAX, F(0)), (H_MAX, GAP)]
    points = []
    for (a,b), (c,d) in zip(corners, corners[1:]+corners[:1]):
        points.extend(sample(a+(c-a)*i/48, b+(d-b)*i/48) for i in range(48))
    return points


def render():
    current = boundary()
    box = box_boundary(BASE, CENTER)
    r37 = box_boundary(R37, spectrum(R37))
    r39 = box_boundary(R39, spectrum((12,13,21)))
    ring = sorted(vertices(RADIUS), key=lambda p: around(p, CENTER))

    def main(p):
        return 280+45000*(p[0]-CENTER[0]), 350-90000*(p[2]-CENTER[2])

    def inset(p):
        return 1002+5600*(p[0]-F(23,100)), 610-5600*(p[2]-F(45,100))

    def polygon(points, xy, style):
        text = " ".join("%.2f,%.2f" % xy(p) for p in points)
        print(f'<polygon points="{text}" {style} stroke-linejoin="round"/>')

    print("""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1300 705" width="1300" height="705">
<title>Perpendicular type 3 · Round 40 spectral exclusion</title>
<desc>Ordered trace-one shifts around (19, 21, 37) / 77. The exclusion extends to equal lower eigenvalues. A smaller three-interval box contains the dashed hexagon of radius 1/554. The inset compares Rounds 37, 39 and 40.</desc>
<rect width="1300" height="705" fill="#fbfbfa"/>
<g font-family="Helvetica,Arial,sans-serif" fill="#152f3c">
<text x="48" y="48" font-weight="bold" font-size="28">Perpendicular type 3 · All eigenbases</text>
<text x="48" y="82" font-size="18">Trace-one eigenvalue shifts from (19, 21, 37) / 77 in thousandths</text>""")
    purple = 'fill="#dfdbf3" stroke="#675b9a"'
    polygon(current, main, purple+' stroke-width="2.5"')
    polygon(box, main, 'fill="#cbdff6" stroke="#437ab1" stroke-width="2"')
    polygon(ring, main, 'fill="#a2dbcf" stroke="#146a60" stroke-width="2.4" stroke-dasharray="7 5"')
    for i in range(-4, 15, 2):
        x = 280+45*i
        opacity = ".39" if i == 0 else ".16"
        print(f'<path d="M{x} 122 V564" stroke="#58747d" opacity="{opacity}"/>')
        print(f'<text x="{x}" y="591" text-anchor="middle" font-size="16">{i}</text>')
    for i in range(-2, 3):
        y = 350-90*i
        opacity = ".39" if i == 0 else ".16"
        print(f'<path d="M100 {y} H910" stroke="#58747d" opacity="{opacity}"/>')
        print(f'<text x="84" y="{y+5}" text-anchor="end" font-size="16">{i}</text>')
    print("""<circle cx="280" cy="350" r="5" fill="#152f3c"/>
<path d="M756 292 H829 L845.67 275" fill="none" stroke="#675b9a" stroke-width="1.5"/>
<circle cx="845.67" cy="275" r="3.5" fill="#675b9a"/>
<text x="743" y="287" text-anchor="end" font-size="18" font-weight="bold" fill="#493e76">Equal lower eigenvalues</text>
<text x="743" y="311" text-anchor="end" font-size="16" fill="#493e76">L = M</text>
<text x="505" y="629" font-size="18" text-anchor="middle">Smallest eigenvalue shift</text>
<text transform="translate(40 345) rotate(-90)" text-anchor="middle" font-size="18">Largest eigenvalue shift</text>
<g transform="translate(949 92)">
<rect width="20" height="18" fill="#dfdbf3" stroke="#675b9a" stroke-width="1.6"/>
<text x="34" y="15" font-size="18" font-weight="bold">Round 40 exclusion</text>
<text x="34" y="42" font-size="16">10.047 ≤ H ≤ 10.147</text>
<text x="34" y="66" font-size="16">0 ≤ M − L ≤ 0.646</text>
<text x="34" y="91" font-size="15">Scaled so that LMH = 300</text>
<rect y="111" width="20" height="18" fill="#cbdff6" stroke="#437ab1" stroke-width="1.6"/>
<text x="34" y="126" font-size="17" font-weight="bold">Inner box, same H range</text>
<text x="34" y="149" font-size="15">5.135 ≤ L ≤ 5.235</text>
<text x="34" y="171" font-size="15">5.681 ≤ M ≤ 5.781</text>
<rect y="193" width="20" height="18" fill="#a2dbcf" stroke="#146a60" stroke-width="1.6" stroke-dasharray="5 3"/>
<text x="34" y="208" font-size="17" font-weight="bold">Trace-one radius 1/554</text>
<text x="34" y="232" font-size="15">All three shifts stay within this limit.</text>
<path d="M0 256 H308" stroke="#a8b9bc"/>
<text y="290" font-size="17" font-weight="bold">Trace-one spectra</text>
<text y="314" font-size="15">Same axes with absolute values</text>
</g>""")
    for i in range(5):
        x = 1002+56*i
        print(f'<path d="M{x} 415 V610" stroke="#58747d" opacity=".2"/>')
        print(f'<text x="{x}" y="634" text-anchor="middle" font-size="14">{(23+i)/100:.2f}</text>')
        if i < 4:
            y = 610-56*i
            print(f'<path d="M1002 {y} H1226" stroke="#58747d" opacity=".2"/>')
            print(f'<text x="989" y="{y+5}" text-anchor="end" font-size="14">{(45+i)/100:.2f}</text>')
    polygon(r37, inset, 'fill="#be729b" stroke="#7f2c5c" stroke-width="1.6"')
    polygon(r39, inset, 'fill="#f2d8ac" stroke="#ad7123" stroke-width="1.6"')
    polygon(current, inset, purple+' stroke-width="1.7"')
    print("""<text x="1009" y="500" font-size="15" font-weight="bold" fill="#7f2c5c">Round 37</text>
<text x="1110" y="486" font-size="15" font-weight="bold" fill="#493e76">Round 40</text>
<text x="1144" y="578" text-anchor="end" font-size="15" font-weight="bold" fill="#895714">Round 39</text>
<text x="48" y="675" font-size="16">The middle eigenvalue shift equals minus the sum of the two plotted shifts. All shaded regions include their boundaries.</text>
</g></svg>""")


if __name__ == "__main__":
    render()
