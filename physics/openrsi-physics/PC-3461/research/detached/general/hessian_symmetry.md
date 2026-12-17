# Saddle points on reflection-symmetric branches

Set \(F_\gamma=\tfrac23\log(K/K_{\rm aff}^{\gamma})\) in the
[comparison theorem](structural_slope.md). Write \(\ell\) for the
length with unit sum of inward slopes, and \(h\) for the right
slope in that normalization.

**Two results.** At every odd order there is a non-affine saddle on
the positive signed branch for all \(\gamma>1\) sufficiently close
to one. The neighborhood can depend on the order. For the specific
multiplier \(\sqrt2\) we also certify an interior saddle at each of
the first six odd orders, including the previously numerical
order-one example. These calculations concern individual stationary
points and leave possible additional critical points open.

## 1. Local statement at every odd order

Use the coordinates \((h,u)\) from the [quadratic gap](structural_slope.md#5-excluding-the-boundary-at-every-order)
near the homogeneous resonance. Here \(u\) is the signed square
root of \(A-T\), with the sign of \(W_L\) on the non-affine sheet.
Put \(\delta=\gamma-1\), \(\mathcal A(h,u)=A(\ell(h,u),h)\).
Then
\[
                 F_\gamma=-u^2-\delta\mathcal A(h,u).
\]
Reflection at odd order preserves the amplitude sign and takes
\(h\) to \(1-h\). Thus \(\mathcal A_h(1/2,u)=0\). At the seed
\(\mathcal A_{hh}<0\) by the tilt calculation of the same proof.
Moreover \(\mathcal A_u<0\). Indeed the [odd-order first variation](../../../BRANCH_TOPOLOGY.md#the-sign-at-all-odd-orders)
shows \(K_\epsilon<0\) for initial amplitude \(\epsilon=W_L\) in
the fixed-interval volume normalization. There \(du/d\epsilon>0\)
and \(d\mathcal A=dT\) at zero amplitude, with vanishing tilt
derivative. In particular \(\ell_u\ne0\), since \(A_\ell>0\).

The equation \(2u+\delta\mathcal A_u(1/2,u)=0\) gives an analytic
branch with \(u(0)=0\) and \(u'(0)=-\mathcal A_u(1/2,0)/2>0\).
For sufficiently small positive \(\delta\), the full gradient
vanishes there. The mixed derivative is zero and
\[
    (F_\gamma)_{uu}=-2-\delta\mathcal A_{uu}<0,\qquad
    (F_\gamma)_{hh}=-\delta\mathcal A_{hh}>0 .
\]
These signs persist in the corresponding length and tilt coordinates
since the differential of \((u,h)\mapsto(\ell,h)\) at the profile is
diagonal and invertible. The branch is attached to Kerr by construction.

## 2. Interval certificates at the specified multiplier

For \(\gamma=\sqrt2\), the table gives rounded values. The checker
proves the signs on the entire isolating boxes. Its last two
columns are the actual Hessian entries of \(F_\gamma\), with
opposite signs to the margins of the original comparison test.

| Order | \(K\) | Length curvature | Tilt curvature |
|---:|---:|---:|---:|
| 1 | 0.03846560646535475176 | −8.627265386 | 1.447726199 |
| 3 | 0.04276474423613662400 | −2.054711708 | 0.2422823590 |
| 5 | 0.04352428311201861684 | −0.8239254708 | 0.07497649717 |
| 7 | 0.04373937257412754717 | −0.4157179270 | 0.03077813457 |
| 9 | 0.04381876479827838262 | −0.2397520036 | 0.01495428660 |
| 11 | 0.04385352563880481028 | −0.1510730923 | 0.008138440856 |

Use the [rigorous half-interval method](../../../ODD_PEAKS.md#1-matching-at-a-regular-interior-point)
on \([-1,1]\). With left variables \(x=(g,u,a,e)\), here \(u\)
denotes the initial derivative of \(G\), \(a\) the inward slope
of \(Q\), and \(e=W_L\). At the midpoint take
\[
 E=(Q',G',w),\quad S=(Q',G',ew),\quad R=(Q,G,eY),
 \qquad w=W/e,\quad Y=G''/e .
\]
The matching conditions are \(S_L+S_R=0\) and \(R_L-R_R=0\).
At equal initial data, \(E=0\) is sufficient and the two
tangent directions are \((d,d)\), \((v,-v)\), with \(d,v\)
the generators of the kernels of \(DE,DR\) normalized to last
entry one. Their ranks are checked by interval matrix inversion.

For arbitrary slopes \(a_L,a_R\) on this fixed interval,
\[
 m=(2-(a_L+a_R)/2)/6,\quad q=(a_L-a_R)/4,\quad
 \ell=2/(a_L+a_R),\quad h=a_R/(a_L+a_R).
\]
On the symmetric line, \(m=(2-a)/6\) and \(q=0\).
Write \(J(m)=\log(8m^3(1-m)^2(1-2m))\). The symmetric objective is
\(B(x)=\tfrac23(\log K(x)-\gamma J(m))\), up to a constant.
The [checker](hessian_symmetry.py) reuses the full power-series
jet, nodal and tail checks from [verify_odd_peaks.py](../../../verify_odd_peaks.py).
It replaces \(K\) in the stationary equations by \(B\).
Thus it solves \((E,DB\,d)=0\) using the checked contraction
of that proof with the same radii, evaluating the matrix on the
whole input box. The supplied [centers](hessian_symmetry.txt) only
specify those boxes. Since the objective is invariant under reflection,
stationarity in the antisymmetric direction is automatic.

Let \(DB=\mu^\top DE\) there, and
\(H=D^2B-\sum_i\mu_i D^2 E_i\). On the matched pairs use
\((\log K_L+\log K_R)/2\) for the first log term. Reflection
makes the mixed Hessian entry zero. The symmetric entry is
\(d^\top H d\). The antisymmetric entry equals
\[
 v^\top H v-\frac{2\mu_3}{e}DE_3 v+
 \frac{2\gamma}{3}
 \left[\frac{J''(m)}{36}
       +\frac{m^{-2}+(1-m)^{-2}}{2}\right]v_a^2 .
\]
The first correction is the product rule for the matched variable
\(ew\). The second replaces the radial Hessian of the Kerr term
already included in \(H\) by its tilt Hessian. Indeed on the
straight antisymmetric variation \(m'=0,\ q'=v_a/2\), and
\[
 \log K_{\rm aff}=J(m)+\log(1-q^2/m^2)+
                        \log(1-q^2/(1-m)^2).
\]
Finally divide the two entries by \((-d_a/a^2)^2\) and
\((-v_a/(2a))^2\) respectively to obtain the displayed curvatures.
Both denominators are checked to be nonzero. The first row gives
a stationary point with the same data to the displayed precision
as the comparison note's numerical solve.

Replay from the problem directory with python-flint 0.6.0 and
assertions enabled.

~~~sh
python3 -B research/detached/general/hessian_symmetry.py
~~~

These are interval calculations and written arguments outside Lean.
The six certificates individually prove the signed order and saddle
type. They do not assert that the analytically continued small-\(\delta\)
saddles of Section 1 persist all the way to these boxes.

## 3. Effect of the logarithmic slope term

For the [modified comparison](hessian_tilt.md) subtract
\(\tfrac23 c\log(h(1-h))\) from \(F_\gamma\), with \(c\ge0\).
This term has zero first derivative at \(h=1/2\). In length and tilt
coordinates its Hessian there is diagonal with entries \(0,16c/3\).
All the symmetric saddles proved here therefore remain stationary,
and their opposite curvature signs persist.

### Tilt curvature across the upper angular region

For the corrected objective with \(c=1,\gamma=\sqrt2\), at **every**
\(n\ge13\) there is no local maximum on a non-affine profile with
\(K\ge K_n\exp(-10^{-5}b^2)\), where
\(l=n+3,\ b=10/(3l(l+1)-8),\ m=(1-b)/3\) and \(K_n=\exp J(m)\).
This applies to asymmetric profiles too, using the existing analytic
charts on that interval.

Use the phase coordinates \((s,Z)\) with complex radius \(R=.019\)
for \(13\le n\le196\) and \(R=.005\) thereafter. The
[finite coverage](../../../FINITE_WIDE.md#4-curvature-at-degrees-16-through-199)
and [higher-order coverage](../../../OVERLAP_SLOPE.md) locate
these profiles within radius \(r\le\min(.0054,.44R)\). For
\(j=\log(h/(1-h))\), the same estimates give
\(\|D^2j\|<20,\ \|\nabla j\|>1\) there, and
\(j(0)=0,\ \|\nabla j(0)\|<1.16\), whence \(|j|<.007\).

On the complex ball put \(\Gamma=b^{-2}\log(K/K_n)\) and
\(B=b^{-2}\log(K_{\rm aff}/K_n)\). The
[finite chart bounds](../../../ODD_EXTEND.md#ratio-levels) and
[higher-order bounds](../../../PHASE_COUNTS.md#curvature-estimate-for-the-log-ratio)
give \(|\Gamma|\le100R^2\) and affine arguments
\(m_*=m(1+bT),\ q=b(1-b)I\) with \(|T|\le14R^2,\ |I|\le.65R\).
Indeed (9) of the finite chart gives \(7.51|T|\le100R^2\),
and its ratio estimate gives
\(|I-s/\sqrt3|<3R^2\) from \(t_m<1.07,\ t_d<.79,\ e_*<1.02\).
Since \(b<.0124\), expanding the three radial logarithms and two
tilt logarithms gives
\[
 |B|\le7.51|T|+5|T|^2+12|I|^2<112R^2.
\]
Here the radial linear coefficient is
\([3-2m/(1-m)-2m/(1-2m)]/b\), the radial arguments of
\(\log(1+z)\) have moduli bounded respectively by
\(b|T|,\ b|T|/2,\ 2b|T|\) with multiplicities \(3,2,1\), and
\(|m_*|>.329,\ |1-m_*|>.665\). The bound uses
\(|\log(1+z)-z|\le |z|^2/[2(1-|z|)]\).

Up to an additive constant the corrected objective multiplied by
\(3/2\) is \(b^2(\Gamma-\sqrt2 B)+2\log(2\cosh(j/2))\).
The first term has directional second derivatives bounded by
\(2b^2\cdot260/.56^2<.26\) by Cauchy on lines of radius
\(R-r\). In the unit direction of \(\nabla j\), the last term has
second derivative at least
\(\tfrac12\operatorname{sech}^2(.007/2)-20(.007/2)>.42\).
This strictly positive direction excludes a local maximum.
The estimate leaves the lower angular region open.
