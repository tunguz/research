# Positive orientation near the upper angular endpoint

Let \(g,P,D,K,X,\Phi\) be the [regular jet and incoming residual](slope_contact.md).
For every stable nonconstant half-line with either sign of the axis curvature,
\[
 \boxed{\quad 5/16\le g\le171/512,\qquad 3/8\le P\le1/2,\qquad
 .04382\le K\le K_e\quad\Longrightarrow\quad X\Phi>0.\quad}
\]
Here \(K_e\) is the [upper strip cutoff](contact_upper.md).
This excludes simultaneous first and second derivative zeros in the box.
The proof combines the incoming cone with two new bounds on stable states.
It uses interval arithmetic outside Lean.

## A two-sided bound before the cone

Use the [canonical coordinates and reverse estimates](../../../ALL_CONE.md#4-an-unconditional-reverse-bound-on-the-upper-angular-band)
with \(5/64\le d\le .15,\ z=d^2\). Write
\[
 N=M-.75zE^2,\qquad B=Z+dRE/2,\qquad Y=p+1.5dEB .
\]
At any inward physical coordinate \(x\ge1/4\), if \(R\le2\) and \(M\le6\), then
\[
 N\sqrt{.90-.134N}<Y<N\sqrt{1.10-.134N}.                       \tag{1}
\]

Indeed the reverse estimates through the crossing \(dR=2\)
include every cut with \(x\ge1/4\), by
[the short transfer](../../../ALL_CONE.md#6-short-transfer-to-the-axis).
On this segment \(R'\le1.35-.15M-R^2\), so \(R\le2\) persists.
Also \(M\) decreases. The bounds in §4 there give
\(0<N\le M\), \(|E|<1.66\), \(E^2\le N\), \(R>-1\) throughout the future.
For late times the original \(d_*=.25, M_*=2\) barrier gives
\[
 Y=M f-.75z L E^2+\varepsilon M,\quad
 |\varepsilon|\le1.65z,\quad
 f=\sqrt{1-hM},\quad L=(1-1.5hM)/f,\quad h=m(1-m)/(2-m).
\]
Since \(f,L\to1\) and \(N>.968M\) eventually, the limit bounds on
\(Y/N\) lie between \(1\pm 1.65(.15)^2/.968\). This gives (1) eventually.

For a possible earlier contact use the exact derivative in
[the reverse comparison](../../../ALL_CONE.md#up-to-the-crossing-r2)
for \((Y-N\sqrt{A-.134N})'/N\). The checker uses
\(5/64\le d\le.15,\ 0\le N\le6,\ -1\le R\le2,\ |E/\sqrt N|\le2\).
The comparison derivative is strictly positive at the upper contact
\(A=1.10\) and strictly negative at the lower contact \(A=.90\).
For the lower comparison the sign shortcut drops
\(-.75z(E^2/N)R(A-1.5(.134)N)/\sqrt{A-.134N}\) only if
\(R\le0\) and \(A-1.5(.134)N\le0\), so this term is nonpositive.
Both signs rule out a last contact before the strict late inequalities.

At any cut we also discard intervals violating
\[
      (-R)(1+.133 M+.008M^2)<1 .
\]
This follows immediately from the [global bound](../../../MID_RADIAL.md#4-a-global-bound-in-canonical-coordinates)
\(R>-\exp(-hM)\) and \(h\ge2/15\).

## Two enlarged incoming cones

Use [the uniform cone](../../../ALL_CONE.md#2-the-cone) at a cut with
\(x\ge1/4,\ 5/64\le d\le d_*,\ M\le M_*,\ R\le1.2,\ p\le4,\ |E|\le2\).
The following additional rows are valid, with the reference chart
frozen during differentiation.

| \(d_*\) | \(M_*\) | \(K_*\) | \(C\) | \(a\) | \(b\) | \(g_*\) |
|---|---|---|---|---|---|---|
| .12 | 3.5 | 1.70 | 4.40 | 8.00 | 3.80 | 1.90 |
| .15 | 3.0 | 1.58 | 3.10 | 6.60 | 3.00 | 1.90 |

The state bounds used in the original proof for \(M\le2\) require
modification. Here \(R\le1.2\) persists by \(1.35<1.2^2\). The reverse
estimates above ensure \(|E|<1.66\) and
\(\mathcal D\ge-2M+7E^2\) in the entire future.
On either barrier or between them use
\[
 t^2=(\Omega^2 E^2+Z^2)/M,\qquad
 p/M=f+z(w-.75L E^2/M)-t^2\theta,
 \qquad |w|\le1.90 .
\]
Here \(L>0\) and \(\theta=1.5d v_1(v_2+dRv_1/2)\) in the
[energy reduction](../../../ALL_CONE.md#1-stable-states),
where \(\Omega^2v_1^2+v_2^2=1\).
We have \(\theta\ge-.14\) by \(\Omega>1.75,\ R>-1\) and \(d\le.15\).
Since \(\Omega^2\le10/3\), the energy identity gives
\[
 2.1t^2\le 2+2Rp/M\le2+2.4(1+1.90z+.14t^2),\qquad t<1.8 .
\]
The checker starts its energy intersections at \([0,1.8]\) and
verifies both barrier signs, the lower bounds for \(Y/M,p/M\),
positive growth and all three cone faces by the same formulas
as the uniform cone. The original late-time initialization is unchanged.

For increasing angular constant use the
[forcing terms](halfline_interval.md#1-an-incoming-cone-with-increasing-angular-constant).
Set \(z_*=(.15)^2\). In both rows
\[
 W\ge W_0=1-2.4z_*-3(.71)z_*^2>.94,\qquad a-b\sqrt{M_*}>.88 .
\]
The rational checks in the driver give
\[
 .88W_0>.71M_*(1+1.90z_*)z_* ,\qquad
 C W_0>4(.15)(.4+.71 z_*/2).
\]
These suffice since \(\sqrt{M_*}<2\) and \(|E|<2\). Thus the added
forcing improves the growth and inward inequalities. With
\(D_1=\delta Y+L\delta(U+.75z E^2)>0\) at the test, the variation
has positive orientation by the same growing-normal argument.

## Continuous cover

The [driver](scale_top.py) uses the [direct angular chart](below_warp.md#a-direct-angular-calculation)
with \(s=c_*-K\) and \(c_*\) the binary64 value of \(.0438893\).
There is no curvature sign cut or \(3g\le1\) restriction. Its closed roots are
\[
 g\in[i,i+1]/512,\quad P\in[j,j+1]/1024,\quad s\in[0,5/65536],
 \qquad 160\le i<171,\quad 384\le j<512.
\]
They cover the stated angular range since \(c_*>K_e\) and
\(c_*-5/65536<.04382\). The binary64 lower cutoff rounds down.
The axis series uses \(D=(c_*-s)/(2gP)\), with
\(Xs=-K/P-4gP(1-g)<0\). In particular \(XK>0\).

The [physical interval solver](interior_warp.md#tests-on-each-box)
keeps the same raw exclusions, tail tests, conditioning on volume velocity,
arithmetic assumptions and fallback cones. It starts at \(x=3/8\),
uses a maximum step of \(3/8\), and permits the incoming test when
the physical radial component is negative. The canonical bound
\(R>-1\) is valid on the stable shots under test.
Only the choice of basis for bounding the homogeneous errors changes.
The first propagated frame is reordered as \((0,3,2,5,4,1)\)
before the frame selection, with projection thresholds \(1.1,.10\).
The solver validates the inverse by intervals at each step and
transforms all original error columns into this frame.
The new tests use the full intervals at each cut.
When inconclusive, split \(s\) if its radius exceeds
\(.008\max(r_g,.72r_P)\), otherwise split the larger weighted input.
All bisections check their exact displacements. Each tile must finish
with one more leaf than internal nodes and no unresolved children.

From the repository root run
`python3 -B research/detached/general/scale_top.py --jobs 5`.
Use `--source` with `lower`, `upper`, `cones` or `flow` for a translation unit.
The replay checks its source hashes. Output per root is
\(i,j\), nodes, positive cones, exclusions, trial steps and maximum depth.

~~~text
PASS lower barrier 83 cells
PASS upper barrier 473 cells
PASS d 0.120 with 310693 leaves 621322 cells
PASS d 0.150 with 92656 leaves 185248 cells
PASS 1408 {'nodes': 136280, 'good': 31493, 'excluded': 37351, 'steps': 10271432} depth 15
~~~

These results use existing global estimates about stable shots and the
interval implementations referenced above. This calculation alone
makes no assertion for parameters outside the stated box.
