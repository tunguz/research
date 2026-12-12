"""Print the Round 41 SVG. Only the illustration uses floating point."""
from fractions import Fraction as F
from math import atan2, isqrt
from region import (CENTER, DET, GAP, H_MIN, H_MAX, R39, R40, RADIUS,
                    cubes, inside, spectrum, vertices)

R37 = tuple((n-F(1,20), n+F(1,20)) for n in (5,6,10))


def around(p, center):
    return atan2(p[2]-center[2], p[0]-center[0])


def box_boundary(intervals, center):
    """Intersect a three-interval box with the determinant surface."""
    points = set()
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        for endpoint in intervals[i]:
            x = [None]*3
            x[i] = endpoint
            product = DET/x[i]
            lo = max(intervals[j][0], product/intervals[k][1])
            hi = min(intervals[j][1], product/intervals[k][0])
            if lo >= hi:
                raise ArithmeticError("empty side")
            for n in range(33):
                x[j] = lo+(hi-lo)*n/32
                x[k] = product/x[j]
                if not all(l <= t <= h for t,(l,h) in zip(x, intervals)):
                    raise ArithmeticError("invalid normalized boundary")
                points.add(spectrum(x))
    return sorted(points, key=lambda p: around(p, center))


def boundary(low=H_MIN, high=H_MAX, cap=GAP):
    """Sample the four sides in (H, M-L) with interior rational points."""
    def sample(h, gap):
        # L = (sqrt(1200/H + gap^2) - gap)/2. Increasing L at fixed
        # H decreases M-L. At zero gap we instead round L downward.
        q = 10**12
        l = (F(isqrt((4*DET/h+gap**2)*q*q//1)+int(gap > 0), q)-gap)/2
        p = spectrum((l, DET/(h*l), h))
        if not inside(p):
            raise ArithmeticError("point outside the strip")
        return p

    corners = [(low,cap), (low,F(0)), (high,F(0)), (high,cap)]
    return [sample(a+(c-a)*i/48, b+(d-b)*i/48)
            for (a,b),(c,d) in zip(corners,corners[1:]+corners[:1]) for i in range(48)]


def render():
    current = boundary()
    r37 = box_boundary(R37, spectrum((5,6,10)))
    r39 = box_boundary(R39, spectrum((12,13,21)))
    r40 = boundary(*R40)
    ring = sorted(vertices(RADIUS), key=lambda p: around(p, CENTER))
    dense = [tuple(a+(b-a)*i/32 for a,b in zip(p,q))
             for p,q in zip(ring,ring[1:]+ring[:1]) for i in range(32)]
    if not all(inside(p) for p in r39+r40+dense):
        raise ArithmeticError("failed containment")

    def main(p):
        return 100+16000*(p[0]-F(23,100)), 680-16000*(p[2]-F(45,100))

    def inset(p):
        h3, gap3 = cubes(p)
        return 924+360*float(gap3)**(1/3), 660-270*(float(h3)**(1/3)-9.4)

    def polygon(points, xy, style):
        text = " ".join("%.2f,%.2f" % xy(p) for p in points)
        print(f'<polygon points="{text}" {style} stroke-linejoin="round"/>')

    def dot(xy, radius):
        x,y = xy(CENTER)
        print(f'<circle cx="{float(x):.2f}" cy="{float(y):.2f}" r="{radius}" fill="#152f3c"/>')

    print("""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1210 810" width="1210" height="810">
<title>Perpendicular type 3 · Round 41 spectral exclusion</title>
<desc>Ordered spectra of Alice’s trace-one marginal. The exclusion connects the regions from Rounds 39 and 40. The dashed hexagon bounds the trace-one radius of 1/133. The Round 37 region remains separate. The inset shows determinant-normalized coordinates.</desc>
<rect width="1210" height="810" fill="#fbfbfa"/>
<g font-family="Helvetica,Arial,sans-serif" fill="#152f3c">
<text x="48" y="47" font-weight="bold" font-size="28">Perpendicular type 3 · All eigenbases</text>
<text x="48" y="81" font-size="18">The Round 41 exclusion connects the two earlier regions around (12, 13, 21) / 46 and (19, 21, 37) / 77.</text>""")
    blue = 'fill="#cbdff6" stroke="#437ab1"'
    purple = 'fill="#dfdbf3" stroke="#675b9a"'
    amber = 'fill="#f2d8ac" stroke="#ad7123"'
    green = 'fill="#a2dbcf" stroke="#146a60"'
    polygon(current, main, blue+' stroke-width="2.6"')
    polygon(r37, main, 'fill="#dca6c3" stroke="#7f2c5c" stroke-width="2.1"')
    polygon(r39, main, amber+' stroke-width="2.2"')
    polygon(r40, main, purple+' stroke-width="2.2"')
    polygon(ring, main, green+' stroke-width="2.5" stroke-dasharray="8 5"')
    for i in range(10):
        x = 100+80*i
        print(f'<path d="M{x} 120 V680" stroke="#58747d" opacity=".17"/>')
        print(f'<text x="{x}" y="706" text-anchor="middle" font-size="15">{(46+i)/200:.3f}</text>')
        if i < 8:
            y = 680-80*i
            print(f'<path d="M100 {y} H820" stroke="#58747d" opacity=".17"/>')
            print(f'<text x="85" y="{y+5}" text-anchor="end" font-size="15">{(90+i)/200:.3f}</text>')
    dot(main, 5)
    print("""<text x="460" y="746" font-size="18" text-anchor="middle">Smallest eigenvalue</text>
<text transform="translate(26 400) rotate(-90)" text-anchor="middle" font-size="18">Largest eigenvalue</text>
<text x="447" y="194" font-size="17" text-anchor="middle" font-weight="bold" fill="#493e76">Round 40</text>
<text x="234" y="316" font-size="16" text-anchor="middle" font-weight="bold" fill="#7f2c5c">Round 37</text>
<text x="600" y="631" font-size="16" text-anchor="middle" font-weight="bold" fill="#895714">Round 39</text>
<g transform="translate(860 124)">
<rect width="20" height="18" fill="#cbdff6" stroke="#437ab1" stroke-width="1.6"/>
<text x="34" y="15" font-size="18" font-weight="bold">Round 41 exclusion</text>
<text x="34" y="42" font-size="16">9.42 ≤ H ≤ 10.147</text>
<text x="34" y="66" font-size="16">0 ≤ M − L ≤ 0.646</text>
<text x="34" y="91" font-size="15">Includes Rounds 39 and 40</text>
<rect y="121" width="20" height="18" fill="#a2dbcf" stroke="#146a60" stroke-width="1.6" stroke-dasharray="5 3"/>
<text x="34" y="136" font-size="17" font-weight="bold">Trace-one radius 1/133</text>
<text x="34" y="161" font-size="15">All three eigenvalue shifts are</text>
<text x="34" y="182" font-size="15">bounded by this radius.</text>
<circle cx="10" cy="214" r="5" fill="#152f3c"/>
<text x="34" y="220" font-size="16">Center at (65, 69, 119) / 253</text>
<path d="M0 250 H305" stroke="#a8b9bc"/>
<text y="282" font-size="17" font-weight="bold">Determinant-normalized view</text>
<text y="305" font-size="15">L ≤ M ≤ H, scaled so LMH = 300</text>
</g>""")
    polygon(current, inset, blue+' stroke-width="2"')
    polygon(r39, inset, amber+' stroke-width="1.6"')
    polygon(r40, inset, purple+' stroke-width="1.6"')
    polygon(dense, inset, green+' stroke-width="1.6" stroke-dasharray="5 4"')
    for i in range(5):
        y = 660-54*i
        print(f'<path d="M924 {y} H1158" stroke="#58747d" opacity=".2"/>')
        print(f'<text x="912" y="{y+5}" text-anchor="end" font-size="14">{9.4+i/5:.1f}</text>')
        if i < 4:
            x = 924+72*i
            print(f'<path d="M{x} 444 V660" stroke="#58747d" opacity=".2"/>')
            print(f'<text x="{x}" y="681" text-anchor="middle" font-size="14">{i/5:.1f}</text>')
    dot(inset, 3.6)
    print("""<text transform="translate(861 552) rotate(-90)" text-anchor="middle" font-size="15">H</text>
<text x="1041" y="709" text-anchor="middle" font-size="15">M − L</text>
<text x="48" y="786" font-size="16">On the left, the middle eigenvalue equals one minus the two plotted values. All shaded regions include their boundaries.</text>
</g></svg>""")


if __name__ == "__main__":
    render()
