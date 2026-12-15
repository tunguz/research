# Kerr control for the homogeneous gravitational squashing mode

For growing modes with nonzero Hopf momentum, see the separate [helicity-two calculation and threshold proof](charged.md).

This is a single physical gravitational sector of the equal-spin extremal Kerr–AdS₅ exterior, in units of the AdS radius. It gives a small independent check of the [full tensor calculation](../qnm/). Frequencies use $\exp(-i\omega v)$ with the boundary clock normalized by unit mean lapse divided by the Hopf radius. The mode is invariant under both angles, so rigid frame changes do not shift its frequency.

## Results

The following damped frequencies were found using two radial formulations. The rows are indexed by increasing modulus within each displayed list. No completeness or overtone count is inferred. A real metric gives partners $-\bar\omega$.

| Index | $s=3/5$ | $s=7/5$ |
|---:|---:|---:|
| 0 | $5.10442481-2.20885385i$ | $5.28942863-3.70539479i$ |
| 1 | $7.08252752-4.89149344i$ | $8.66515271-7.63829358i$ |
| 2 | $9.63819526-7.39807437i$ | $13.15365619-11.80924204i$ |
| 3 | $12.63404458-9.85030033i$ | $17.93401079-16.14891922i$ |

[The numerical table](frequencies.csv) includes changes with resolution, contour shape and independent static shooting. The maximum difference among the reported $N\ge64$ comparisons and shooting values was below $9\times10^{-11}$. These are numerical consistency checks, without a continuum error bound. For this particular Kerr sector a positive radial potential independently excludes exponential growth. These conclusions do not extend automatically to the coupled harmonics of a non-Kerr solution.

## Reduction at fixed dilaton

Use the [Kerr conventions](../matching.md#2-background-and-harmonic-gauge), $x=r^2$, $s=r_+^2$, $m=2s(1+s)^2$, $d=s^2(1+2s)$, $e=md$, $B=(x-s)^2(x+1+2s)$ and $b=x+d/x$. Write $\eta=d\psi+\cos\theta\,d\phi/2$. The homogeneous ansatz in ingoing coordinates is
$$
 g=-H^2 f\,dv^2+2H\,dv\,dx+\tfrac14 X\,d\Omega_2^2+
 Y(\eta+C\,dv)^2.
$$
The seed fields are $H=1/(2\sqrt b)$, $f=4B/x$, $X=x$, $Y=b$, $C=-\sqrt e/(x^2+d)$, up to an additive rigid choice of $C$. The volume and shape fields are
$\varphi=X\sqrt Y$ and $\sigma=\frac12\log(Y/X)$.

Integrate the three-dimensional orbit out of the Einstein action. With the first two terms of the metric defining $g_2$ and with the electric momentum fixed, the resulting two-dimensional density divided by $\sqrt{-g_2}$ and a constant angular volume is
$$
 \varphi R_2+\frac{2}{3\varphi}(\nabla\varphi)^2
 -\frac{2\varphi}{3}(\nabla\sigma)^2+\mathcal P,\qquad
 \mathcal P=\varphi(12+8/X-2Y/X^2)-\frac{Q^2}{2\varphi Y}.
$$
Indeed the round two-sphere contributes $8/X$, and the angular curvature of the Hopf connection contributes $-2Y/X^2$. For the logarithmic radii $U=\log X/2$ and $V=\log Y/2$, the integrated warp terms are $\varphi((2\,dU+dV)^2-2(dU)^2-(dV)^2)$. The electric Lagrangian before division by the two-volume is $\varphi Y(C')^2/(2H)$. Subtracting $QC'$ and using $Q=\varphi Y C'/H=4\sqrt e$ gives the indicated sign. The Maxwell equations make $Q$ constant in both coordinates, so every nonzero-frequency perturbation has $\delta Q=0$.

Fix $\delta\varphi=0$ using radial gauge, admissible because $\varphi'>0$. The physical shape amplitude $S$ is then $\delta\sigma$. In a different radial gauge use $\delta\sigma-\sigma'\delta\varphi/\varphi'$. Primes in this section denote $x$ derivatives. With the frequency factor suppressed write $L=\delta H/H$ and $D=4\varphi\sigma'/(3\varphi')=-8d/[3(3x^2+d)]$. The $xx$ and mixed $x$-upper, $v$-lower equations and charge conservation give
$$
 \delta X/X=-2S/3,\quad \delta Y/Y=4S/3,\quad
 L'=D S',\qquad \delta f=-D fS,\qquad
 (\delta C)'=C'(L-4S/3).
$$
For example the two constraint equations before variation are
$-\varphi''+(\log H)'\varphi'+2(\varphi')^2/(3\varphi)-2\varphi(\sigma')^2/3=0$
and $-\varphi'\partial_v f/2-(2\varphi/3)\nabla^x\sigma\,\partial_v\sigma=0$.
Set $L(\infty)=\delta C(\infty)=0$ to leave the clock and rotation source unchanged.

The shape equation is $\nabla_a(\varphi\nabla^a\sigma)+3\mathcal P_{,\sigma}/4=0$. Since $H f\varphi=2B$, substituting the constraints cancels the undifferentiated lapse variation against the background equation. The result is
$$
 (2B S')'-W S-i\omega(2\varphi S'+\varphi' S)=0, \tag{1}
$$
$$
\begin{aligned}
 W&=-\tfrac34H\mathcal P_{,\sigma\sigma}+(2BD\sigma')'\\
  &=4\,\frac{9x^4+18dx^2+
 (16s^6+88s^5+88s^4+24s^3)x-3d^2}{(3x^2+d)^2}.
\end{aligned}
$$
The remaining two-dimensional metric equation follows from the $v$ component of the diffeomorphism identity. Once the two constraints vanish the metric residual is proportional to the metric, and the identity states that this proportionality factor has zero time derivative. It vanishes at nonzero frequency. The $x$ identity then gives the dilaton equation. As a separate check, [reconstruction.py](reconstruction.py) constructs the full local metric two-jet and differentiates all 15 coordinate Einstein components at two sample points with exact algebra and arbitrary $S,S',L,\delta C$. Changing the derived $S''$ by one triggers a nonzero residual as expected.

## End conditions and the sign of the spectrum

The non-normalizable boundary solution has a constant leading shape variation. Zero boundary source selects $S=O(x^{-2})$. For $\omega\ne0$ the finite ingoing horizon row is $2i\omega\varphi_H S'_H+(W_H+i\omega\varphi'_H)S_H=0$. At zero frequency the horizon indicial parameter is $W_H/[2(1+3s)]=(6+8s)/(1+3s)$, the homogeneous entry of the [transverse determinant](../local_seeds.md#homogeneous-characteristic-polynomial).

Let $dr_*/dx=\varphi/(2B)$ and $\Phi=e^{-i\omega r_*}S$. Equation (1) becomes
$$
 -(2B\Phi')'+W\Phi=\omega^2\frac{\varphi^2}{2B}\Phi. \tag{2}
$$
The numerator polynomial of $W$ is strictly increasing for $x\ge s>0$, and $W_H=12+16s>0$. For $\mathrm{Im}\,\omega>0$ the ingoing solution decays exponentially at the horizon in static coordinates. Multiply (2) by $\bar\Phi$ and integrate. Both boundary terms vanish, so $\omega^2$ must be positive real for a nonzero solution. This excludes growing modes in this homogeneous channel. The argument assumes the nonzero-frequency constraints and makes no claim about stationary charge variations.

For $\mathrm{Im}\,\omega<0$ the outgoing branch in the ingoing chart is proportional to
$$
 e^{2i\omega r_*}\sim
 \exp\!\left[-\frac{i\omega\varphi_H}{(1+3s)(x-s)}\right]
 \times\text{a power of }x-s.
$$
On a real radial line this branch is flat at the extremal horizon. Smoothness by itself cannot distinguish it from a retarded solution. We select the branch continued from the upper half frequency plane. In the positive real frequency half-plane rotate $x-s$ into the lower half-plane with initial direction $1-i\kappa$ and $\kappa>-\mathrm{Im}\,\omega/\mathrm{Re}\,\omega$. The outgoing exponential then grows along the contour. The bounded horizon solution excludes it. This selection connects to the upper half-plane by first deforming the radius there and then continuing $\omega$ at fixed contour. The noninteger zero-frequency indicial powers warn against identifying a string of nearly imaginary real-grid roots with individual resonances. We make no claim about the branch-cut spectral density.

## Numerical details and a conditional non-Kerr check

For [Chebyshev collocation](squashing.py) put $u=\sqrt{s/x}$, $z=1-u$, $S=u^4T$, $g=\sqrt{1+(1+2s)u^4}$ and $A=(1-u^2)^2(1+(2+1/s)u^2)$. Primes now denote $z$ derivatives. The pencil, including the finite endpoint rows, is
$$
 \tfrac s2[uA T''+(uA'-5A)T'-4A'T]-uWT
 =i\omega\sqrt s [ugT'+(ug'-5g)T/2].
$$
Use $z=t-i\kappa t(1-t)^2$, $0\le t\le1$. The positive real part of $u$ and $\mathrm{Im}\,u/\mathrm{Re}\,u=\kappa t(1-t)<1$ along the test contours place $x$ in the right half-plane away from the extra poles and square-root zeros. On the real line the first $s=7/5$ mode is fairly stable at degrees 32–64. Beyond degree 96 conditioning deteriorates and spurious damped roots proliferate. The table uses $\kappa=1.8$, $N=64$ with additional degrees and rotations for checks.

The [independent shooting calculation](flux.py) uses (2) and the Riccati variable $P=2B\Phi'/\Phi$. Integrate $P'=W-(\omega^2\varphi^2+P^2)/(2B)$ from both ends along $z=t-i\kappa t(1-t)^3$ and equate $P$ at an interior match. The leading horizon and outer values are $-i\omega\varphi$ and $-4B/x$. The two checks change the cutoffs, match position, integration tolerance and contour angle. These calculations seek the roots near the collocation guesses, with no exhaustion of the complex plane.

[profile_check.py](profile_check.py) compares the gauge-invariant shape from the full tensor solver with (1) on the real interval. For the first $s=7/5$ frequency and radial scale 4, the relative shape discrepancy after removing the leading $u^4$ and fitting a constant complex factor was about $9\times10^{-8}$ at tensor radial count 40. Refinement of a real-grid calculation need not reduce this further.

For the [complex multi-panel tensor calculation](../qnm/panels.py), compare the horizon plus 125 real samples from affine compactification coordinate 0.24 through 0.996. Normalize the scalar reference to $T=1$ at infinity, use the ratio of the two endpoint values of the rotated scalar eigenvector for the horizon, and integrate (1) inwards from the boundary for the outer samples. At panel orders 16, 20 and 24 the relative shape errors were $8.7\times10^{-11}$, $3.7\times10^{-11}$ and $1.9\times10^{-10}$. The corresponding absolute frequency differences were below $2\times10^{-9}$ when targeting the scalar frequency plus $10^{-4}$. The more strongly damped frequencies were much more sensitive to the target in the tensor pencil. The primary check gives no assurance of similar accuracy for those modes.

There is also a selection rule if a simple isolated homogeneous physical mode continues differentiably in the full problem, with a compatible ingoing prescription. Averaging the first variation over $U(2)$ eliminates every nontrivial angular type in the background variation. Indeed the unperturbed mode and its adjoint are invariant, so the first variation of the frequency is an invariant linear functional. This includes variations of the boundary operator. At branch order zero the linear horizon variation has no homogeneous component. At branch order one the [moving Kerr shift](../deformed/README.md) gives $ds/d\tau=1134/(3575\cdot105)$, and the mean lapse normalization has no further first-order correction from degree four. Therefore the predicted first derivative for the $s=7/5$ primary mode is
$$
 \frac{d\omega}{d\tau}\bigg|_0=
 \frac{1134}{3575\cdot105}\frac{d\omega_K}{ds}
 \simeq0.00113946666-0.00410381224i.
$$
This assumes simplicity across all coupled angular sectors. The scalar calculation cannot establish that hypothesis. The derivative in [verify.py](verify.py) uses left and right generalized eigenvectors and differences of the matrices at adjacent radii.

Run with NumPy, SciPy and SymPy in this directory.

~~~sh
python3 -B verify.py
python3 -B reconstruction.py
python3 -B profile_check.py
~~~
