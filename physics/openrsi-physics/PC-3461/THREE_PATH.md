# The attached disk and slope counts at order three

Use the ordered interval and the variables of
[the enlarged phase chart](FIVE_ENLARGED.md), now with
\[
 n=3,\quad l=6,\quad \lambda=42,\quad b=5/59,\quad
 m=(1-b)/3,\quad\alpha=2(1-m),\quad\beta=2(1-2m),\quad
 K_3=m^3\alpha^2\beta,\qquad L_3=K_3 e^{-10^{-4}b^2}.
\]
Let \(C_3\) denote the [certified local peak](ODD_PEAKS.md).
The shooting enclosure gives the strict rational bracket
\[
 0.04276568038184674045188 < C_3 < 0.04276568038184674045190 .
\]

**Result.** In the completed order-three space over \(K\ge L_3\),
the connected component of the homogeneous resonance is a closed
disk with exactly one angular critical point, the peak \(C_3\).
The non-affine fibers on that disk are as follows.

| Angular value | Profiles on the disk |
|---|---|
| \(L_3\le K<K_3\) | two open arcs, one per sign |
| \(K=K_3\) | one negative open arc |
| \(K_3<K<C_3\) | one negative circle with two reflection-fixed profiles |
| \(K=C_3\) | the negative peak |
| \(K>C_3\) | none |

The [prescribed slope-ratio table](PHASE_COUNTS.md#counts-when-the-slope-ratio-is-also-prescribed)
also holds on this disk with \(C_3\) in place of \(M_n\).

For \(K\ge K_3\) put
\[
 \sigma^2=\langle G/m-1\rangle_x/b,\qquad
 F=\log(G/m)/b,\qquad s=\langle\sqrt3 XF\rangle,\qquad
 Z=\langle\eta F\rangle,\quad\eta=\sqrt{13}P_6(X),\quad
 \rho=\sqrt{|s|^2+|Z|^2}.
\]
Every such profile with \(\sigma\le.030,\ \rho\le.029\) is in
the disk. This includes all with \(\sigma\le.018\) and all
reflection-fixed profiles with \(\sigma\le.030\). In terms of
the two positive axis slopes, \(k_L+k_R=4b(1-(1-b)\sigma^2)\)
by integrating \(Q_{xx}=6G-2\). For any profile outside this disk
with \(K\ge C_3\) we obtain the stronger separation
\[
       \sigma>.0238,\qquad k_L+k_R<737117653/2175625000 .
\]
The [volume estimate](THREE_VOLUME.md) and [enlarged chart](THREE_ENLARGED.md)
now exclude all such competitors. The [global theorem](THREE_GLOBAL.md)
applies these disk counts to every profile over \(K\ge L_3\).

## 1. Complex chart

Write \(\Gamma=\log(K/K_3)/b^2\). Use
[the five updates](PHASE_CHART.md#one-iteration) and
[the simultaneous inverse estimates](FIVE_ENLARGED.md#2-simultaneous-estimates-for-the-four-complementary-inverses)
with radius \(R=.034\). The table uses exactly the norm definitions
of [the iteration bounds](FIVE_ENLARGED.md#1-the-bounds-for-one-iteration).
Each entry multiplies \(R\). The potential row is a derived estimate.

| Symbol | Chart | Real start |
|---|---:|---:|
| \(F_2\) | 1.344 | 1.48 |
| \(F_a\) | 1.166 | 2.2 |
| \(F_m\) | 3.019 | 95 |
| \(U_2\) | 3.24 | 6.8 |
| \(U_m\) | 3.56 | 22 |
| \(U_z\) | 8.82 | 16 |
| \(v_2\) | 3.425 | 3.8 |
| \(j_2\) | 4.425 | 8.2 |
| \(g_m\) | 1.287 | 1.9 |
| \(g_d\) | .91 | 1.4 |
| \(\kappa_m\) | .544 | .017 |
| \(V_*\) | 9.296 | 11 |
| \(\Delta\) | .43 | .86 |
| \(v_m,j_m\) | 7.355, 8.474 | 320, 320 |
| \(g_2\) | .789 | 1.2 |
| \(U_a\) | 5.9 | 24 |
| \(C_m\) | .692 | 1.48 |

These are the changes to the comparison.

* The final Jacobi norm is \(K'_3<1.283\) by exact integration.
  The [complementary sum](ODD_EXTEND.md#4-analytic-chart-on-a-larger-ball)
  using the terms to 400 and .044 tail gives \(S<.84\).
  Keep \(\nu=.95\) on the complex ball.
* For the four multipliers \(R_i,T_i,A_{1,i},A_{2,i}\) use
  \(1.2/\sqrt l,.900,.638,.693\). For the two derivative bounds
  use \(.55,.681\). Direct summation to 160 with the same tails
  suffices since \(2(\lambda-2)\le140\). Keep the .674 inverse
  and the other constants in the estimates.
* Use \(200\) in place of \(120\) in the final scalar majorant.
  The [verifier](three_path.py) checks the gaps, strict inclusion
  in every row and \(|\Gamma|<200R^2\) throughout \(\rho<R\).

This gives a unique holomorphic fixed point as there. In the
identification of its germ the transverse variation now has third
derivative of degree three, hence degree six and nonzero \(Z\)
coefficient. The same analytic continuation and endpoint arguments
give regular profiles, and the image of the real ball is open in
the completed order space by the [strict inequalities and simple
index](FIVE_PATH.md#1-a-small-holomorphic-chart).

## 2. Capture for small means

Here \(K\ge K_3,\ \sigma\le s_0=.030\). The zero-mean case
is the seed by equality in the mean test. Apply
[the real estimates](FIVE_ENLARGED.md#3-initial-estimates-for-real-candidates)
with shift zero. Now \(2<c_b=(5+4b)/((2+b)(1+2b))<2.2\).
The inverse mean gives
\(\langle e^2/(1+e)\rangle_x\le c_b b^2\sigma^2\).
All the displayed initial integrated bounds there hold with
\(5.22\) replacing \(5.13\), since \(2.5(2+b)<5.22\).
In particular \(D_u\ge0\) and \(k\ge0\).

Keep the relative error \(.96\sigma\) for \(Q/(b(1-x^2)),h,ht\).
Use lower bounds \(.97,.97\) for the first two and
\(t_0=.94\) for both \(t,1/t\). With
\(M=\max(\|f\|_\infty,\|v\|_\infty,\|j\|_\infty)\), the nonlinear
endpoint cost is below \((.45+.032M)\sigma\), using
\(2/(bs_0)^2<\exp(13)\). Including the same linear and mean terms
gives
\[
 \|f\|_\infty\le(21+.032M)\sigma,\quad
 \|u\|_\infty\le(4.7+.032M)\sigma,\quad M\le(72.6+.16M)\sigma .
\]
Thus \(M<2.2,\ \|f\|_\infty<.64,\ \|u\|_\infty<.145,\ 1+e>.5\).
Since \(\exp u<1.2\), the [weighted square estimate](FIVE_JACOBI.md#1-variables-and-preliminary-estimates)
with \(A=1.2\) yields \(\langle e^2\rangle_x\le2.65 b^2\sigma^2\)
using \(1.2 c_b<2.65\). In the bound for \(A_0\) use denominator
\(.97\). The two-ended estimates, real Riccati inequality, integrated
flux and energy tests now give the real column of §1.

When \(\rho\le.029\), apply the [repeated estimates](FIVE_ENLARGED.md#4-repeated-estimates-for-the-same-real-profile)
with \(r_p=.029,\ s_0=.030,\ t_0=.94,\ \nu=.89\), exponential
argument capped at 2.2, and the new \(5.22\) throughout.
Four passes put the real profile strictly in the chart. The spectral
index equals three throughout the real comparison by the contour
test. Thus every such profile is the chart point for its parameters.

For \(\sigma\le.018\), \(\rho\le\|F\|_2\le\sqrt{c_b/t_0}\sigma<.029\).
For reflection symmetry \(s=0\), and the following sharper test
works to \(\sigma=s_0\). Testing the transformed \(U\) flux
against \(\eta\), using the real rows \(g_d,U_z\), gives
\[
 |U_6|=|\langle U\eta\rangle|
 \le \frac{\sqrt{13}(6s_0^2+1.4\cdot16 R^2)}{.97t_0\cdot39}.
\]
Indeed the gap is \(42-2/h>39\), the flux remainder costs
\(6s_0^2/(ht_0)\), and \(\|g U_\theta\|_1\le g_d U_z R^2\).
For \(f,v,j\) the projection on \(\eta\) in \(dX/2\) has sup norm
below \(a=8.8 b s_0\sqrt{13/t_0}<1\). Apply the
[entropy duality test](FIVE_JACOBI.md#3-projection-with-the-volume-measure)
in this unweighted measure. The entropy mean is at most
\(3c_b b^2 s_0^2/t_0\), since \(k\ge0\). As \(\eta\) has zero
mean the \(k\) term of \(j\) drops out of the projection, giving
\[
 15(Z-.4U_6)^2\le 15Z^2-12ZU_6+3U_6^2
 \le3c_b(1+a/(3(1-a)))s_0^2/t_0 .
\]
These bounds give \(|Z|<.029\). At the certified symmetric peak
\(\sigma^2=(2b-k_L)/(2b(1-b))\) gives \(\sigma<.02031\)
by the [shooting enclosure](verify_odd_peaks.py), so this particular
peak lies in the chart.

Finally suppose \(K\ge C_3\) and \(\sigma\le.0238\).
Using the zero-shift entropy \(S_0\) of
[the global bound](THREE_JACOBI.md), we have
\[
 3e^2/(1+e)\le S_0,\qquad
 \langle S_0\rangle_x/b^2
 =3c_b\sigma^2-(1-K_3/K)(1-4mb\sigma^2/\beta)/b^2.
\]
The subtracted term exceeds .00141 by the lower bracket on \(C_3\).
Thus \(\rho^2\le\|F\|_2^2\le(2.2\cdot.0238^2-.00141/3)/t_0<.029^2\).
This proves the stated separation once the outer annulus is excluded.

## 3. Curvature, exclusion and topology

Use the [bivariate Taylor proof](ODD_EXTEND.md#6-hessian-and-transition-counts)
to degree 36. The angular output is even in \(s\) by reflection.
Thus the [exact polynomial recurrence](odd_extend_jets.py)
at the nineteen integer tilts from 0 to 18 suffices by interpolation
in the squared tilt. The coefficients on a line with first variation
\(a X+P_6\) up to a constant are converted to \(s,Z\)
using \(\sqrt3,\sqrt{13}\). Let \(A_i\) bound the sum of the absolute
normalized coefficients at degree \(i\). We get
\[
 \Gamma_1+\Gamma_2\le .304|Z|-16.34Z^2-4.26s^2
 \le .304^2/48-4.26\rho^2,\quad 0<\Gamma_Z(0)<.304,\quad
 200R^2+\sum_{i=1}^{36}A_i R^i<.266 .
\]
Here \(\Gamma_i\) is the homogeneous part of degree \(i\).
By the maximum modulus principle on complex lines the remainder
is bounded by \(.266(\rho/R)^{37}\). At each of
\(\rho=.022,.029\) we check
\[
 .304^2/48-4.26\rho^2+\sum_{i=3}^{36}A_i\rho^i
       +.266(\rho/R)^{37}<-10^{-4}.
\]
The left side is convex in \(\rho^2\), so the entire intervening
annulus is excluded from \(K\ge L_3\).

On \(\rho\le r_0=.022\), the Hessian variation from zero is below
\[
 \sum_{i=3}^{36} i(i-1)A_i r_0^{i-2}
 +6\cdot200\sum_{i>36}i^2(r_0/R)^{i-2}<1.5 .
\]
The first sum uses the product rule on each monomial and unit
directions. The second uses the Cauchy bound on each homogeneous
polynomial as in the bivariate proof. Consequently
\[
             \operatorname{diag}(7,31)<-D^2\Gamma<35I .
\]
All real candidates captured in §2 therefore lie in the inner
superlevel. That superlevel is compact, lies in the open image
of the chart and stays strictly away from the bounding circle.
It is relatively open and closed over \(K\ge L_3\). Strict concavity
gives just one critical point there, an interior maximum. This
must be the captured local maximum since the chart is open. It
lies on \(s=0,\ Z>0\) by reflection and the derivative at zero.

Strict radial decrease from the maximum gives the closed disk and
one strictly convex oval at each lower level through \(L_3\).
The [affine crossing argument](FIVE_PATH.md#3-the-attached-disk-and-the-path-to-the-peak)
now applies. Both halves of the monotone affine resonance through
the seed remain in the disk down to \(L_3\) by relative openness
and closedness. These supply the only two affine marks below
\(K_3\), each transverse. At \(K_3\) there is just the seed.
The superlevel through \(K_3\) with that point removed is connected,
so it has the negative sign of the certified peak throughout.
Below \(K_3\) each transverse crossing exchanges the signs.
The fixed segment from the seed to the peak increases strictly
in \(K\) and is non-affine except at the seed.

## 4. Prescribed ratios

Write \(J=\log(k_R/k_L)\) in this section. As in
[the ratio argument](FIVE_SEPARATION.md#2-rotation-of-the-ratio-gradient),
\(J=\int_0^\pi g\,d\theta\), so the complex bound is
\(\pi\cdot1.287 R\). Reflection makes the series odd in the tilt.
Divide by the tilt and interpolate in its square at the eighteen
integers \(1,\ldots,18\) squared. These suffice since the resulting
polynomial in the square has degree at most 17. The linear term
is \(-2(1-b)s/\sqrt3\). For coefficient sums \(B_i\) of this
ratio series, normalized as for the angular series, we get
\[
 \pi\cdot1.287R+\sum_{i=1}^{36} B_i R^i<.174,\qquad
 \sum_{i=2}^{36}i(i-1)B_i r_0^{i-2}+
 \frac{2\cdot.174}{.0013^2}(.0233/R)^{37}<.30 .
\]
The second term uses the remainder bound on the complex ball
of radius .0233 and Cauchy's second derivative estimate on each
line of radius .0013. Hence \(\|D^2J\|<.30\) and
\(\|\nabla J\|>1\) on the real disk. The ratio gradient turns
at speed at most .30 per unit arclength, while the outward normal
of any level oval turns at speed at least
\(7/(.304+35r_0)>.30\). The former has winding zero since it
extends without zeros to the disk, and the latter has winding one.
Thus there are exactly two nondegenerate ratio extrema. Applying
[the signed argument](AFFINE_SIGN.md#5-exact-signed-counts-throughout-the-upper-strip)
gives the prescribed counts including the affine crossings.

## Replay

Run with assertions enabled and python-flint. The
[verifier](three_path.py) checks the rational inequalities,
shooting peak and both sets of degree-36 jets. The analytic
arguments and [computational certificate](three_path_replay.txt)
are outside Lean.

~~~sh
python3 -B three_path.py
~~~
