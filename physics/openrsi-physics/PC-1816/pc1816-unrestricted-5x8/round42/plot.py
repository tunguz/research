"""Print the Round 42 SVG. Only the illustration uses floating point."""
from fractions import Fraction as F
from math import atan2, isqrt
from region import (CENTER, DET, R37, R41, R42, RADIUS, cubes, in_strip,
                    spectrum, vertices)


def around(p, center):
    return atan2(p[2]-center[2], p[0]-center[0])


def previous_box():
    """Intersect the Round 37 box with the determinant surface."""
    points = set()
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        for endpoint in R37[i]:
            x = [None]*3
            x[i] = endpoint
            product = DET/x[i]
            lo = max(R37[j][0], product/R37[k][1])
            hi = min(R37[j][1], product/R37[k][0])
            if lo >= hi:
                raise ArithmeticError("empty side")
            for n in range(33):
                x[j] = lo+(hi-lo)*n/32
                x[k] = product/x[j]
                if not all(l <= t <= h for t,(l,h) in zip(x,R37)):
                    raise ArithmeticError("invalid normalized boundary")
                points.add(spectrum(x))
    return sorted(points, key=lambda p: around(p, spectrum((5,6,10))))


def boundary(strip, start=F(0)):
    """Sample the H and M-L boundaries with rational points."""
    def sample(h, gap):
        # Increasing L at fixed H decreases M-L. Round L up at the
        # maximum gap, down at the minimum gap.
        q = 10**12
        l = (F(isqrt((4*DET/h+gap**2)*q*q//1)+int(gap > start), q)-gap)/2
        p = spectrum((l, DET/(h*l), h))
        if not in_strip(p, strip) or cubes(p)[1] < start**3:
            raise ArithmeticError("invalid strip boundary")
        return p

    low,high,cap = strip
    corners = [(low,cap), (low,start), (high,start), (high,cap)]
    return [sample(a+(c-a)*i/48, b+(d-b)*i/48)
            for (a,b),(c,d) in zip(corners,corners[1:]+corners[:1]) for i in range(48)]


def render():
    old = boundary(R41)
    extension = boundary(R42, R41[2])
    r37 = previous_box()
    ring = sorted(vertices(RADIUS), key=lambda p: around(p, CENTER))
    dense = [tuple(a+(b-a)*i/32 for a,b in zip(p,q))
             for p,q in zip(ring,ring[1:]+ring[:1]) for i in range(32)]
    if not all(in_strip(p,R42) for p in r37+dense):
        raise ArithmeticError("failed containment")

    def main(p):
        return 100+16000*(p[0]-F(23,100)), 680-16000*(p[2]-F(45,100))

    def inset(p):
        h3, gap3 = cubes(p)
        return 924+210*float(gap3)**(1/3), 660-270*(float(h3)**(1/3)-9.4)

    def polygon(points, xy, style):
        text = " ".join("%.2f,%.2f" % xy(p) for p in points)
        print(f'<polygon points="{text}" {style} stroke-linejoin="round"/>')

    def dot(xy, radius):
        x,y = xy(CENTER)
        print(f'<circle cx="{float(x):.2f}" cy="{float(y):.2f}" r="{radius}" fill="#152f3c"/>')

    print("""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1210 810" width="1210" height="810">
<title>Perpendicular type 3 · Round 42 spectral exclusion</title>
<desc>Ordered trace-one spectra. The Round 42 extension connects the earlier regions from Rounds 37 and 41. The hexagon (20, 23, 39) / 82 has radius 1/361. The inset shows the same regions after scaling the determinant to 300.</desc>
<rect width="1210" height="810" fill="#fbfbfa"/>
<g font-family="Helvetica,Arial,sans-serif" fill="#152f3c">
<text x="48" y="47" font-weight="bold" font-size="28">Perpendicular type 3 · All eigenbases</text>
<text x="48" y="81" font-size="18">The Round 42 exclusion connects the earlier regions from Rounds 37 and 41.</text>""")
    blue = 'fill="#cbdff6" stroke="#437ab1"'
    green = 'fill="#a2dbcf" stroke="#146a60"'
    rose = 'fill="#e5adca" stroke="#7f2c5c"'
    amber = 'fill="#ffdc8c" stroke="#845007"'
    polygon(old, main, blue+' stroke-width="2.4"')
    polygon(extension, main, green+' stroke-width="2.4"')
    polygon(r37, main, rose+' stroke-width="2.1"')
    for i in range(10):
        x = 100+80*i
        print(f'<path d="M{x} 120 V680" stroke="#58747d" opacity=".17"/>')
        print(f'<text x="{x}" y="706" text-anchor="middle" font-size="15">{(46+i)/200:.3f}</text>')
        if i < 8:
            y = 680-80*i
            print(f'<path d="M100 {y} H820" stroke="#58747d" opacity=".17"/>')
            print(f'<text x="85" y="{y+5}" text-anchor="end" font-size="15">{(90+i)/200:.3f}</text>')
    polygon(ring, main, amber+' stroke-width="2"')
    dot(main, 4.2)
    print("""<text x="460" y="746" font-size="18" text-anchor="middle">Smallest eigenvalue</text>
<text transform="translate(26 400) rotate(-90)" text-anchor="middle" font-size="18">Largest eigenvalue</text>
<text x="548" y="387" font-size="19" text-anchor="middle" font-weight="bold" fill="#305f90">Round 41</text>
<text x="227" y="214" font-size="16" text-anchor="middle" font-weight="bold" fill="#7f2c5c">Round 37</text>
<path d="M313 305 L242 386 H121" fill="none" stroke="#845007" stroke-width="1.5"/>
<text x="121" y="409" font-size="16" font-weight="bold" fill="#704508">Radius 1/361</text>
<text x="121" y="433" font-size="16">(20, 23, 39) / 82</text>
<g transform="translate(860 122)">
<rect width="20" height="18" fill="#a2dbcf" stroke="#146a60" stroke-width="1.6"/>
<text x="34" y="15" font-size="18" font-weight="bold">Round 42 extension</text>
<text x="34" y="42" font-size="16">9.42 ≤ H ≤ 10.05</text>
<text x="34" y="66" font-size="16">0.646 ≤ M − L ≤ 1.1</text>
<rect y="91" width="20" height="18" fill="#cbdff6" stroke="#437ab1" stroke-width="1.6"/>
<text x="34" y="106" font-size="17" font-weight="bold">Round 41 exclusion</text>
<text x="34" y="132" font-size="16">9.42 ≤ H ≤ 10.147</text>
<text x="34" y="156" font-size="16">0 ≤ M − L ≤ 0.646</text>
<rect y="182" width="20" height="18" fill="#e5adca" stroke="#7f2c5c" stroke-width="1.6"/>
<text x="34" y="197" font-size="17" font-weight="bold">Round 37 exclusion</text>
<text x="34" y="222" font-size="15">Contained in the extension</text>
<path d="M0 249 H305" stroke="#a8b9bc"/>
<text y="281" font-size="17" font-weight="bold">Determinant-normalized view</text>
<text y="305" font-size="15">L ≤ M ≤ H, scaled so LMH = 300</text>
</g>""")
    polygon(old, inset, blue+' stroke-width="1.8"')
    polygon(extension, inset, green+' stroke-width="1.8"')
    polygon(r37, inset, rose+' stroke-width="1.5"')
    for i in range(5):
        y = 660-54*i
        print(f'<path d="M924 {y} H1155" stroke="#58747d" opacity=".2"/>')
        print(f'<text x="912" y="{y+5}" text-anchor="end" font-size="14">{9.4+i/5:.1f}</text>')
    for i in range(6):
        x = 924+42*i
        print(f'<path d="M{x} 444 V660" stroke="#58747d" opacity=".2"/>')
        print(f'<text x="{x}" y="681" text-anchor="middle" font-size="14">{i/5:.1f}</text>')
    polygon(dense, inset, amber+' stroke-width="1.4"')
    dot(inset, 2.6)
    print("""<text transform="translate(861 552) rotate(-90)" text-anchor="middle" font-size="15">H</text>
<text x="1041" y="709" text-anchor="middle" font-size="15">M − L</text>
<text x="48" y="786" font-size="16">The left plot uses trace-one spectra. The radius bounds the largest absolute shift among all three eigenvalues.</text>
</g></svg>""")


if __name__ == "__main__":
    render()
