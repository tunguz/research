"""SVG illustration. All spectral decisions are made in region.py."""
from fractions import Fraction as F
from math import atan2
from region import BASE, EARLIER, CUTS, TRIANGLE, polygon, round37, spectrum


def neighborhood():
    radius = F(1,20)
    points = []
    for i in range(3):
        j,k = (i+1)%3,(i+2)%3
        for sign in (-1,1):
            c = list(BASE)
            c[i] += sign*radius
            rest = 300/c[i]
            lo = max(BASE[j]-radius,rest/(BASE[k]+radius))
            hi = min(BASE[j]+radius,rest/(BASE[k]-radius))
            for n in range(21):
                c[j]=lo+(hi-lo)*n/20
                c[k]=rest/c[j]
                a = spectrum(c)
                if not round37(a):
                    raise ArithmeticError("normalized boundary")
                points.append((a[0],a[2]))
    return sorted(points,key=lambda p: atan2(p[1]-F(10,21),p[0]-F(5,21)))


def render():
    def xy(x,y):
        return (90+1700*float(x),720-1700*(float(y)-.30))
    def poly(vertices,fill,stroke,width):
        pts=' '.join('%.3f,%.3f'%xy(*p) for p in vertices)
        print(f'<polygon points="{pts}" fill="{fill}" stroke="{stroke}" stroke-width="{width}" stroke-linejoin="round"/>')
    print("""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1080 810" width="1080" height="810">
<title>Perpendicular type 3 · Necessary spectral bounds</title>
<desc>Ordered trace-one spectra with smallest eigenvalue on the horizontal axis and largest eigenvalue on the vertical axis. The region passing the two Round 28 bounds has been reduced by more than half. The small Round 37 exclusion lies in the interior.</desc>
<defs><clipPath id="frame"><rect x="90" y="125" width="595" height="595"/></clipPath></defs>
<rect width="1080" height="810" fill="#fbfbfa"/>
<g font-family="Helvetica,Arial,sans-serif" fill="#152f3c">
<text x="48" y="52" font-weight="bold" font-size="29">Perpendicular type 3 · Necessary spectral bounds</text>
<text x="48" y="84" font-size="17">Alice’s trace-one marginal, with eigenvalues ordered from smallest to largest</text>
<g clip-path="url(#frame)">""")
    poly(TRIANGLE,'#e6ebef','#b4c0c5',1.5)
    poly(polygon(EARLIER),'#f2d8ac','#ad7123',2)
    poly(polygon(CUTS),'#a2dbcf','#146a60',2.7)
    print('</g>')
    for n in range(8):
        x,y=xy(n/20,.3+n/20)
        print(f'<path d="M90 {y} H685 M{x} 125 V720" stroke="#58747d" opacity=".19"/>')
        print(f'<text x="{x}" y="745" font-size="15" text-anchor="middle">{n/20:.2f}</text>')
        print(f'<text x="78" y="{y+5}" font-size="15" text-anchor="end">{.3+n/20:.2f}</text>')
    poly(neighborhood(),'#7f2c5c','#7f2c5c',1.2)
    x,y=xy(5/21,10/21)
    print(f'<path d="M{x+5} {y-3} l35 -29 h88" fill="none" stroke="#7f2c5c" stroke-width="1.4"/>')
    print(f'<text x="{x+45}" y="{y-41}" fill="#7f2c5c" font-size="15">Round 37</text>')
    print("""<text x="387" y="784" font-size="18" text-anchor="middle">Smallest eigenvalue</text>
<text transform="translate(28 422) rotate(-90)" font-size="18" text-anchor="middle">Largest eigenvalue</text>
<g transform="translate(729 146)">
<text font-size="14" letter-spacing="1.5" font-weight="bold" y="14">AREA OF THE ORDERED TRIANGLE</text>
<text font-size="40" font-weight="bold" fill="#11675b" y="74">20.44%</text>
<text font-size="17" y="104">lies inside the new bounds.</text>
<text font-size="16" y="133">The two Round 28 bounds left 43.42%.</text>
<path d="M0 161 H313" stroke="#a8b9bc"/>
<rect width="18" height="18" fill="#a2dbcf" stroke="#146a60" y="190"/>
<text x="31" y="205" font-size="17" font-weight="bold">Round 38 bounds</text>
<text x="31" y="230" font-size="15">Points inside still require testing.</text>
<rect width="18" height="18" fill="#f2d8ac" stroke="#ad7123" y="258"/>
<text x="31" y="273" font-size="17" font-weight="bold">Excluded by Round 38</text>
<text x="31" y="298" font-size="15">Inside the two Round 28 bounds</text>
<rect width="18" height="18" fill="#e6ebef" stroke="#b4c0c5" y="326"/>
<text x="31" y="341" font-size="17" font-weight="bold">Outside the Round 28 bounds</text>
<rect width="18" height="18" fill="#7f2c5c" y="372"/>
<text x="31" y="387" font-size="17" font-weight="bold">Round 37 exclusion</text>
<text x="31" y="412" font-size="15">Around (5, 6, 10) / 21</text>
<path d="M0 443 H313" stroke="#a8b9bc"/>
<text font-size="15" y="476">The middle eigenvalue equals one</text>
<text font-size="15" y="498">minus the other two. The plot stops</text>
<text font-size="15" y="520">at 0.65 on the vertical axis. All larger</text>
<text font-size="15" y="542">values are already excluded.</text>
</g></g></svg>""")


if __name__=='__main__':
    render()
