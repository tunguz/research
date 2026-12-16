# Prescribing the slope ratio at order zero

15 December 2026 · Negative cosmological constant · Computer-assisted proof outside Lean

Fix the order of the axes, \(\Lambda=-1,\ c=1\) and the volume
interval \([-1,1]\). Let \(k_L,k_R\) be the positive inward slopes
of \(Q\) and write \(J=\log(k_R/k_L)\). Put \(K_0=3267/117649\).

The [local Legendre proof](local.md#upper-range) establishes the
table below for every \(K_0/4\le K<K_0\). The [same-sign result](local.md#same-sign-quadrant)
covers \(WJ>0\) at every positive level. The [combined slope proof](../zero_strip.md)
gives complete counts at every positive level whenever
\(7/25\le k_R/k_L\le25/7\).

**Earlier upper-quarter theorem.** The following ordered non-affine counts hold for
\[
                    \tfrac34 K_0\le K<K_0 .
\]
Let \(r_a(K)>0\) be the positive value of \(J\) at the affine
resonances. On the completed circle, \(J\) has exactly two critical
points, a nondegenerate maximum \(r_*(K)>r_a(K)\) and its reflected
minimum. The function \(r_*(K)\) is real analytic and strictly
decreasing with strictly negative derivative.

| Prescribed log ratio | Number | Sign of \(G'''/G\) on the left |
|---|---:|---|
| \(\lvert J\rvert<r_a\) | 2 | One of each |
| \(\lvert J\rvert=r_a\) | 1 | \(-\operatorname{sgn}J\) |
| \(r_a<\lvert J\rvert<r_*\) | 2 | Both \(-\operatorname{sgn}J\) |
| \(\lvert J\rvert=r_*\) | 1 | \(-\operatorname{sgn}J\) |
| \(\lvert J\rvert>r_*\) | 0 | |

For \(K\ge K_0\) the non-affine count is zero. At the lower edge
the two transition values satisfy
\[
 \begin{aligned}
  .5757&<r_a(3K_0/4)<.5759,\\
  .6058&<r_*(3K_0/4)<.6060 .
 \end{aligned}
\]
In particular, for each prescribed \(0<|J|\le .6058\) there is
a **unique global maximizer of \(K\)** at order zero. It is the
non-affine profile where \(r_*(K)=|J|\), with sign opposite to
\(J\). Indeed \(r_*(K)\to0\) at \(K_0\) by compactness and the
homogeneous maximum. The root lies strictly in the band, and no
lower level can compete. At \(J=0\) the supremum is \(K_0\),
attained only on completion.

The proof below extends the width below resonance by a factor of 25 over the
[previous result](../zero_band.md). A [separate limiting argument](../zero_faces.md)
gives this same counting table for all sufficiently small positive
\(K\), with unknown width. The unresolved intermediate range is confined
to \(K<K_0/4,\ |J|>\log(25/7),\ WJ<0\).

## 1. The continuation argument

Use the [Legendre representation](../../../ZERO_ATTACHMENT.md#1-a-chart-using-two-warp-coefficients).
Set \(m=3/14,\ b=5/14,\ q=9/14,\ A=1-x^2,\ E=(G/m-1)/b\).
Here \(q\) is a constant. Averages use \(dx/2\). Take
\[
  h=\langle E\rangle,\quad s=\langle p_1 E\rangle,\quad
  z=\langle p_3 E\rangle,\quad p_j=\sqrt{2j+1}\, P_j,
  \qquad \Phi=(K/K_0-1)/b^2 .
\]
Near the homogeneous resonance the [analytic chart](../../../ZERO_BLOCKS.md#5-from-closed-boxes-to-a-path)
gives a germ \(E_*(s,z)\) with scalar functions \(h_*,\Phi_*\).
Let \(\mathcal B\) be the union of the 24 centered **closed**
rectangles whose half-widths, in thousandths, are the first two
numbers of each line of the [record](replay.txt). The checker
establishes the following properties.

1. The germ extends analytically as an \(L^2\)-valued function,
   and both scalar functions extend analytically, to an open
   neighborhood of \(\mathcal B\).
2. \(1+b^2\Phi_*<3/4\) on the entire boundary of \(\mathcal B\).

To see why this captures all the required profiles, use the
[order-zero circle theorem](../../../ORDER_ZERO_CONNECTIVITY.md).
Each completed level in the stated range is one circle, containing
both marks, and the marks run continuously up to the homogeneous
point. Thus any profile in the band is accessible by a path from
that point staying in the band. The completed space is a real
analytic surface by the [one-end derivative test](../README.md#only-one-end-needs-to-pass-the-test),
[regular jet continuation](../../../UNIFORM_SHOT.md) and
[local affine sheets](../../../BIFURCATION.md). This includes
analyticity of \(G\) into \(L^2\). Indeed on a fixed normalized
interval the convergent axis germs and ordinary interior flow give
analytic dependence locally on each of finitely many closed pieces.

On the connected component of the preimage of the interior of
\(\mathcal B\) containing the homogeneous point, the equalities
\(E=E_*(s,z),\ h=h_*(s,z),\ \Phi=\Phi_*(s,z)\) follow by the
real analytic identity theorem. For \(E\) one can apply this to
each Legendre coefficient. At a first exit of the path the last
equality persists by continuity. Property 2 contradicts the level
bound. Hence every required profile is in this component.

Moreover \((s,z)\) are local coordinates there. A variation
killing both kills the entire \(L^2\) warp, hence the smooth
variation of \(G\) pointwise. Then \(Q''=6G-2\) and its fixed
Dirichlet data force the \(Q\) variation to vanish too. All initial
jets and \(K\) are recovered from these two functions by the
[axis formulas](../zero_radial.md#from-the-angular-derivative-to-the-shooting-derivative).
Thus the variation is zero. This also follows at a resonance from
the local tilt and amplitude coordinates, since \(G'''/G\) at the
left end varies to first order with amplitude and the affine tilt
varies the ratio of slopes. This proves local invertibility. The
argument requires no assertion that the analytic extension defines
admissible real solutions at arbitrary parameters outside this
component.

## 2. Counting the critical points

Drop the stars. By integration of \(Q''=6G-2\), the exact slopes are
\[
  k_L=2b(H+qs/\sqrt3),\qquad k_R=2b(H-qs/\sqrt3),
  \qquad H=1-qh .
\]
Thus \(J=-2\operatorname{arctanh}(qX/\sqrt3)\) for \(X=s/H\).
Throughout \(\mathcal B\) the interval checks give \(H>1/2\)
and \(D=H+qsh_s>1/2\). Since \(X_s=D/H^2\), we can use
\((X,z)\) as local coordinates. At fixed
\(X\) put
\[
 v=\frac{ds}{dz}=-qsh_z/D,\qquad
 w=\frac{d^2s}{dz^2}=-qs(h_{zz}+2vh_{sz}+v^2h_{ss})/D .
\]
These formulas follow by twice differentiating \(s=X(1-qh)\).
Every box in the cover passes the uniform concavity test
\[
 \left.\partial^2_z\Phi\right|_X
    =\Phi_{zz}+2v\Phi_{sz}+v^2\Phi_{ss}+w\Phi_s<-10.         \tag{1}
\]

On a regular angular level a stationary \(X\) forces
\(\partial_z\Phi|_X=\Phi_z+v\Phi_s=0\) and
\(\partial_X\Phi|_z\ne0\).
Thus at every critical point of \(X\) restricted to the level,
\[
    \frac{d^2X}{dz^2}\bigg|_{K}
      =-\frac{\partial^2_z\Phi|_X}{\partial_X\Phi|_z}\ne0 .
\]
Consequently the number of critical points is locally constant
as \(K\) varies. The implicit function theorem continues each
point and [compactness on closed subbands](../../../COMPACTNESS.md)
prevents additional points from entering. By the
[previous top band](../zero_band.md) this number is two.
Reflection reverses the sign of \(J\). At the maximum of \(J\),
\(X\) is minimal, hence \(\partial_X\Phi|_z>0\) by (1).
Along this analytic critical curve
\[
 \frac{d X_{\min}}{dK}
   =\frac{1}{K_0b^2\,\partial_X\Phi|_z}>0,
 \qquad \frac{d r_*}{dK}<0 .
\]
The two marks are regular ratio points by the
[affine derivative formula](../../../AFFINE_SIGN.md#5-exact-signed-counts-throughout-the-upper-strip).
It also gives the signs on leaving each mark toward the extremum.
Since there are no other critical points, the two arcs between the
extrema are strictly monotone in the ratio. Deleting the two marks
and using these signs gives the table.

## 3. Certified analytic continuation and differentiation

The [verifier](verify.py) uses the full triangular series and
weighted tail majorants in the [radial proof](../zero_radial.md).
Only the germ at zero is needed to identify the Taylor coefficients.
The interpolation records \(h=\langle E\rangle\) in place of the
log ratio, with the same rational reconstructions of \(E\), the
mode and \(\Phi\). The degree is now 46. All bilinear constants
from [the block estimates](../../../ZERO_BLOCKS.md) are retained
except for two improvements to the \(F_{\ge8}\) output with modes
of spatial degree at least 8 in the second input.

* For every centered input, use the smaller of the individual
  block bound and .67 by [the tail estimate](../../../ZERO_BLOCKS.md#3-isolating-the-first-mode-coefficient).
* For first input \(p_1=\sqrt3x\), use .49. Indeed
  \(\nu_{p_1}=-qx/\sqrt3\). In the formula for \(F_i\) combine
  the first and last multipliers on \(xy\), where \(y\) is the
  second input. The other term is tested against \(p_{i2}\) in
  weight 2. With \(c_i=i(i+1)-6,\ g_i=c_i-6\), all the coefficients
  \(c_i/g_i,\,1/g_i,\,\sqrt{c_i}/g_i\) decrease from \(i=8\).
  Bessel's inequality therefore gives
  \[
  \|F_{\ge8}(p_1,y)\|_3
   \le \frac{66q+18b}{60\sqrt3}\|xy\|_3
    +\frac{2\sqrt{66}q}{60\sqrt3}\|\sqrt A y\|_3
   <.49\|y\|_3
  \]
  for nonzero \(y\), using \(x^2+A=1\) and Cauchy–Schwarz.
  The checker verifies the squared constant rationally.

On a rectangle with half-widths \(S,Z\), take the centered complex
polydisk of radii \(u=S+.007,\ v_0=Z+.004\).
The radial code uses \(R=2\) and component bounds \(u/2,v_0/2\).
Since \(u^2+v_0^2<4\), the direction bound for \(s^i z^j\), after
multiplication by \(R^{i+j}\), dominates its absolute norm on the
whole polydisk. The routine sums coefficient bounds through degree
46, then verifies a simultaneous majorant for all higher degrees.
The partial-sum induction of [the triangular proof](../zero_radial.md#controlling-all-higher-taylor-coefficients)
applies without change. It proves absolute uniform convergence in
the \(L^2\) warp norm, including its mean. The
[polynomial energy bound](../zero_radial.md#bounding-the-angular-tail-without-endpoint-evaluation)
gives absolute convergence and a tail bound for \(\Phi\).
The functions agree on overlaps by their common series. This proves
property 1.

The bounds on all tails use integers rounded up in units of
\(10^{-70}\) and the existing rational block constants. The
remaining finite polynomial evaluations use Arb balls at 96 bits.
For either scalar remainder of size \(M\) on the enlarged polydisk
apply the Cauchy bound
\[
  |\partial_s^i\partial_z^j\mathrm{remainder}|
       \le i!j! M/(.007^i .004^j),\qquad i+j\le2 .
\]
Only values are required for property 2. The checker bisects
closed intervals until property 2 holds on every horizontal and
vertical step. For the interior it bisects closed rectangles until
both coordinate signs and (1) are verified. Reflection takes
\((s,z)\) to \((-s,-z)\) and preserves \(h,\Phi\), so the half
\(s\ge0\) suffices.

At the lower level the checker requires additional tests in all
boxes where \(1+b^2\Phi\) could equal \(3/4\). At a mark one must
have \(z=0\), and at an extremum \(\Phi_z+v\Phi_s=0\).
When the respective equality is possible the interval for
\((H+qs/\sqrt3)/(H-qs/\sqrt3)\) must lie strictly between the
exponentials of the two corresponding bounds in the theorem.
The denominator is checked positive. On the half with \(s\ge0\)
this quotient is exactly \(\exp(|J|)\). The run ended with 170
boundary leaves and 311 interior leaves. Every leaf corresponds to a box of parameter
values and may contain no solution.

### Integer arithmetic cross-check

The [second checker](integer_check.py) shares the Taylor coefficients,
operator bounds and tail majorants. It rechecks all the finite
polynomial inequalities separately, with a different subdivision.
It uses the uniform bounds \(1/50000\) on the \(\Phi\) remainder
and \(10^{-9}\) on the \(h\) remainder, verifying that each of
the 24 polydisks satisfies them.

The checker rounds intervals outward in units of \(10^{-40}\).
It sweeps by increasing \(z\ge0\), bounding signed powers directly
from the endpoints and zero. If \(R=-qsh_z\), multiplication by
\(D^3>0\) transforms the strict inequality (1) into
\[
 D\big[D^2(\Phi_{zz}+10)+2DR\Phi_{sz}+R^2\Phi_{ss}\big]
 -qs\Phi_s\big[D^2h_{zz}+2DRh_{sz}+R^2h_{ss}\big]<0 .
\]
Stationarity requires \(D\Phi_z+R\Phi_s=0\).
At the lower edge the log-ratio comparisons use
\(q|s|/H=\sqrt3\tanh(|J|/2)\). To bound \(\sqrt3\tanh(j/2)\)
for each proposed threshold \(j\), use the degree-15 exponential
sum and a tail at most \(2j^{16}/16!\), then integer square roots.
The cross-check passed with 299 interior and 163 boundary leaves.

## Replay

Run from the problem root with assertions enabled, Python,
python-flint and SymPy. The first two commands verify previously
used block bounds. The third reproduces the [new record](replay.txt).
The fourth performs the integer arithmetic cross-check.

~~~sh
python3 -B zero_attachment.py
python3 -B zero_blocks.py
python3 -B research/detached/slope_counts/verify.py
python3 -B research/detached/slope_counts/integer_check.py
~~~

The [all-angle proof](../../../ORDER_ZERO_CONNECTIVITY.md) is a
separate prerequisite. Its upper-band input is the earlier
[one-percent theorem](../zero_band.md), so there is no circular
dependence on this extension.
