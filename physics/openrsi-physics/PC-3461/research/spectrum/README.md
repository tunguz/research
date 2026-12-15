# Gravitational perturbations of the non-Kerr throats

**14 December 2026 · PC-3461 · negative cosmological constant**

**Signs relative to zero.** The [first-branch sign map](zero_sign/README.md) compares the small invariant mode on two non-Kerr horizons and Kerr at the same spins. The horizon with positive small eigenvalue has the least area locally. The [deformed-boundary calculation](../exterior/driven/README.md) distinguishes these solutions by the external source they require.

**Follow-up.** The [metric reconstruction study](../reconstruction/README.md) takes the two certified modes below through the linearized Einstein equations, canonical energy and several timelike end conditions. The scope statements here describe the spectral calculation alone.

Two regular order-one non-Kerr solutions have a gravitational angular eigenvalue below the effective AdS₂ Breitenlohner–Freedman (BF) bound. At one solution an invariant perturbation suffices. At the other, a perturbation varying around the two circles in opposite directions gives the violation. **The extremal Kerr throat with the same two angular momenta stays above the bound in the corresponding sectors in both comparisons.** We also find an analytic example arbitrarily near the order-four Kerr seed.

These statements concern the separated Weyl equation of [Durkee and Reall, (2.19)–(2.24), (2.31)–(2.32)](https://arxiv.org/pdf/1012.4805#page=8) on the spherical cover. They use its printed angular operator (2.20) with inner product (2.23). For an eigenvalue $\lambda=\mu^2-q^2$ the radial exponents are

$$
\Delta_\pm=\tfrac12\pm\sqrt{\tfrac14+\lambda}.
$$

Thus a mode below $-1/4$ has complex weights. This is the paper's effective near-horizon instability criterion. **We have not proved dynamical instability of a black hole.** There is no exterior construction, global boundary condition, reconstruction of a physical growing metric perturbation or quasinormal frequency calculation here. The Weyl variable misses some perturbations, including deformations between near-horizon geometries. In particular, a zero eigenvalue at a bifurcation and a crossing of the BF bound are different events.

## 1. Two finite-amplitude comparisons

We take $\mathrm{Ric}=-g$, $c=1$, $-1\le x\le 1$, $W=G'''/G$, $\tau=[x^n]W$ at $x=0$ and $s_0=G'(0)$. Order $n$ counts interior zeros of $G'''$. The two solutions here are even in $G$, with $W'(0)=\tau$ and $s_0=0$. They have equal positive angular momenta. Fourier labels $(a,b)$ refer to the two primitive positive-spin rotations of [the charge calculation](../physics.md). Each displayed mode has $k^Im_I=0$. Only $(0,0)$ is invariant under the full torus.

| Order-one amplitude | Sector | Computed lowest $\lambda$ | Proved upper bound | Matched Kerr, numerical | Relative area change |
|---:|:---:|---:|---:|---:|---:|
| $-6$ | $(0,0)$ | −0.250467180644 | $< -0.25045$ | −0.240830975822 | +7.692 ppm |
| $+4$ | $(2,-2)$ | −0.250789084149 | $< -0.25078$ | −0.243311196531 | −0.296 ppm |

“Lowest” always means within the specified sector. The upper bounds prove existence below the threshold. They do not certify all the digits in the adjacent numerical column. At $+4$ the computed invariant minimum is $-0.237939332686$, so the invariant calculation alone would have missed the effect. The opposite signs in the last column show why the horizon area comparison alone cannot decide this spectral question.

**What is certified.** The [contraction argument and invariant trial](audit.md) and the [complex Fourier trial](weyl.md) use outward-rounded Arb calculations. Each contraction gives an exact analytic solution in a ball of power series with the specified central derivative, with positive $G,Q/(1-x^2),P,K$ and one simple zero of $W$. The two fixed, smooth trial tensors give the bounds by the Rayleigh principle on those exact metrics. The trials need no eigensolver and no bound on discarded harmonics. Each proof checks the whole interval including the axes. The path from either solution to its seed has only been sampled numerically.

**Matching the spins.** For either reflection-symmetric solution write $q_0=-Q'(1)$, $U=(4-2q_0)/6$, $D=4(1-U)/\sqrt K$ and $\ell=2G(1)\sqrt{P(1)}/q_0$. By [the endpoint identities](../physics.md#1-charges-from-axis-data), the area and each spin in those dimensionless units are

$$
A=\ell^2D/2,\qquad J=A\ell D(q_0+2U)/4 .
$$

The homogeneous Kerr comparator has $G=m$, $A_K=\sqrt{2m^3(1-2m)}/(1-3m)^2$ and $J_K=A_K\sqrt{(1-2m)(1-m)}/(1-3m)$. The spin is strictly increasing on $0<m<1/3$ by log differentiation. The [interval check](matched.py) brackets the spin root within $10^{-13}$ of $0.26802678662712$ and $0.26947633363258$, respectively. It bounds $10^6(A/A_K-1)$ between 7.69 and 7.70 in the first example and between −0.297 and −0.295 in the second. This compares extremal areas at fixed spins. The mass is undetermined.

In both cases $5/9<X=m/(1-3m)<11/7$. This is strictly above the $j=2$ BF interval and below the start of every $j\ge3$ interval in §2. Consequently every torus-invariant mode of each comparator lies strictly above the bound. For equal-spin Kerr the neutral $(a,-a)$ sector uses the same spin blocks with $j\ge|a|$. Indeed the fibre-independent tensors descend to a scalar, a one-form and a trace-free two-tensor on the round two-sphere. Expansion in scalar harmonics, their gradients and trace-free Hessians and their rotations gives the same radial matrix for every azimuthal weight in a fixed spin-$j$ representation by rotational symmetry. This proves the comparison also for $(2,-2)$. It makes no claim about general charged Kerr sectors.

## 2. What happens near each homogeneous seed

A local statement is possible for **every order** in the torus-invariant sector. Here “near” is a neighborhood in the two parameters of the [analytic non-affine family](../../BIFURCATION.md), with the homogeneous Kerr point as origin. No numerical size of these neighborhoods is asserted.

| $n$ | Invariant spectrum relative to the BF bound near the seed |
|---|---|
| $0,1,2,5,8$ | Strictly above for sufficiently small deformations. This allows violations farther away. |
| $3,6,7$ and every $n\ge9$ | At least one eigenvalue strictly below, already at the seed, persisting on both sides. |
| $4$ | The seed saturates the bound. Two analytic curves enclose the region of strict violation on the non-affine family. |

**Seed signs.** Set $X=(n+1)(n+6)/10$ and $S=4j(j+1)$. The [homogeneous determinant calculation](../literature.md) and its [exact algebra](../durkee_reall.py) give, for $j\ge2$, the BF sign test

$$
(S-21X-15)\big[S^2-(10X+14)S-15(3X+1)^2\big] < 0 .
$$

A negative value means a mode below the bound. Zero means saturation. The two-dimensional polarization block is positive since its determinant at zero is $S(S-8)$ and its trace is positive. In the three-dimensional block, eliminating that positive subblock gives a scalar Schur complement at $-1/4$ with the displayed sign. The exceptional $j=0,1$ blocks are positive by the [reduced matrices](weyl.py). The second factor is positive and increasing from $S=21X+15$ onward. For $0\le n\le15$, [integer and rational checks](seed.py) therefore suffice. The strict pairs $(n,j)$ are

$$
(3,4),(6,6),(7,7),(9,8),(10,9),(11,10),(12,10),(13,11),(14,12),(15,12).
$$

Only $(4,5)$ gives equality. For $n\ge16$ take the least odd integer $2j+1\ge\sqrt{18X+15}$. Then

$$
18X+14\le S<18X+18+4\sqrt{18X+15}\le21X+15 .
$$

The last inequality follows from $9(X-1)^2\ge16(18X+15)$ at and above $X=187/5$. At the lower endpoint the second factor is $9X^2+22X-15>0$ and grows with $S$. This proves the strict violation for all remaining orders.

**Persistence.** Identify nearby sections in fixed primitive angles and smooth polar charts at the axes. The analytic integral construction gives smooth variation to any fixed finite regularity by bootstrapping. Trace-free projection and the density identify the nearby invariant tensor spaces. The elliptic quadratic forms on the same $H^1$ domain then change by at most $o(1)\|Y\|_{H^1}^2$. Adding a fixed multiple of the mass makes these forms uniformly coercive. The min–max principle gives continuity of the lowest eigenvalue, so each strict sign persists. A fixed strict trial also suffices on the violating side.

**The borderline case.** The [exact order-four perturbation calculation](transverse.md) gives a simple lowest mode and a quadratic leading term for $\lambda_{\min}+1/4$ in $(\tau,s_0)$. The two boundary curves have tangents $s_0\simeq-0.00099845944\,\tau$ and $s_0\simeq-0.00007184058\,\tau$. On $s_0=-\tau/2000$ the non-Kerr and matched Kerr expansions are respectively

$$
-\tfrac14-3.8758421\cdot10^{-8}\tau^2+O(\tau^4),
\qquad
-\tfrac14+4.0975554\cdot10^{-8}\tau^2+O(\tau^4),
$$

where the quadratic coefficients are displayed rounded. The [rational checks](transverse_shift.py) use exact coefficients and verify the forced eigenfunction equations as polynomial identities. The matched Kerr quadratic form is positive definite. The comparison thus holds for arbitrarily small nonzero $\tau$ on the indicated ray. The same calculation gives the eigenvalue shifts away from zero at orders zero and one.

## 3. Direct spectrum away from the seeds

![Lowest gravitational eigenvalues on the order-one equal-spin slice, showing three different crossings of the BF bound](order_one.png)

The [plotted data](fourier_curves.csv) use 41 independent symmetric order-one solves at half-unit intervals, including the seed. The curves correspond to the same sector on each background. The [refined sign checks](fourier_controls.csv) give the following **numerical estimates**. Each pair of endpoints gives opposite signs of $\lambda_1+1/4$ at every tested truncation. Neither existence of a continuous intervening branch nor uniqueness of a crossing follows from this sampling.

| Family and variable | Sector | Sample pair | Linear interpolation |
|---|:---:|---|---:|
| $n=0,\ \tau=1$, vary $s_0$ | $(0,0)$ | 0.09096 to 0.09097 | 0.09096588 |
| $n=1,\ s_0=0$, vary $\tau$ | $(0,0)$ | −5.63182 to −5.63180 | −5.631808 |
| Same | $(2,-2)$ | 3.61866 to 3.61868 | 3.618671 |
| Same | $(1,-1)$ | 10.4288 to 10.4289 | 10.428808 |

At order zero $\tau=1$, the computed invariant lowest eigenvalue changes from $-0.24757178$ at $s_0=0$ to $-0.25125183$ at $s_0=0.12$. Matched Kerr at the latter point gives $-0.24688889$. This order-zero violation is numerical. A zero central slope does not enforce equal spins at order zero.

The [Fourier grid](fourier_grid.csv) stores the first eight angular eigenvalues and their matched Kerr counterparts for five profiles and all $|a|,|b|\le4$ up to simultaneous sign reversal. There are 41 independent sectors per profile. The columns named k_dot_m and kerr_k_dot_m distinguish sectors with nonzero rotation coupling. They need not agree on the two metrics even when the angular momenta agree. The grid includes modes with $k^Im_I\ne0$ which may already be below the bound on Kerr. It is a finite sample, with no all-sector lower bound.

### Fourier implementation

Use the [reconstructed metric](../../GEOMETRY.md) with $A=Q/G$, $B=Q/(1-x^2)$, $\omega'=\sqrt{K}/(GP^2)$ and $\omega(-1)=0$. In [fourier.py](fourier.py) the orthonormal frame is

$$
E_0=\sqrt A\,\partial_x,\quad E_1=\sqrt{P/A}\,(\partial_{\phi^2}-\omega\partial_{\phi^1}),\quad
E_2=P^{-1/2}\partial_{\phi^1}.
$$

With $\ell_\pm=G(\pm1)\sqrt{P(\pm1)}/B(\pm1)$ the actual Fourier covector for $(a,b)$ satisfies

$$
p_2=a/\ell_-,\qquad p_1=(a/\ell_-+b/\ell_+)/\omega(1),\qquad k^Im_I=-p_1.
$$

This uses $k=-\partial_{\phi^1}$ in the Durkee–Reall convention. The horizontal phase derivative is $i\sqrt{P/A}(p_2-\omega p_1)$ and the fibre derivative is $i p_1/\sqrt P$. The sign of the right primitive rotation accounts for the sum in $p_1$. For even profiles, $(a,-a)$ has $p_1=0$.

Use the unit spin tensors $T_2=u\otimes u$, $T_1=(u\otimes E_2+E_2\otimes u)/\sqrt2$ for $u=(E_0+iE_1)/\sqrt2$, their conjugates, and $T_0=\mathrm{diag}(-1,-1,2)/\sqrt6$ in frame components. At the left axis the polar rotation contributes spin $s$, and at the right axis the positive-spin circle rotates the disk in the other orientation. A regular local Fourier coefficient of disk weight $h$ is radius to power $|h|$ times a smooth function of radius squared. Thus in $GY$ the radial functions in channel $s$ have basis

$$
 (1+x)^{|a-s|/2}(1-x)^{|b-s|/2}
 P_d^{(|b-s|,|a-s|)}(x),\quad d=0,1,\ldots .
$$

The normalized Jacobi basis gives the identity mass matrix for the $G^2$ weight. We integrate the derivative term of (2.20) by parts, include the full lower-order terms, check the raw Hermitian defect and then diagonalize the Hermitian part. The [Weyl calculation](weyl.md) uses intrinsic curvature from the connection. The Fourier implementation uses the horizon equation for Ricci. A third route uses the [transverse identity](transverse.md) with the operator of [Li and Lucietti, (22)](https://arxiv.org/pdf/1509.03469#page=9). After matching the angular sign convention, on invariant tensors this is

$$
\mathcal O^{(2)}Y=2Y+2G\mathcal T Y.
$$

The variable coefficient $G$ belongs inside the eigenproblem. The transverse kernel corresponds to $\lambda=2$. It does not diagnose a BF crossing.

### Numerical checks

* [Invariant solver](weyl.csv) and [strong Fourier residuals](weyl_fourier.csv) evaluate the unprojected second-order equation on fresh nodes. The invariant tests include 111 inputs counting repeated background resolutions. Selected Fourier tests cover 24 profile and sector pairs.
* [Control table](fourier_controls.csv) repeats the tests in §3 at Jacobi degrees 16, 24 and 32 with 64, 84 and 104 quadrature nodes, respectively. Between degrees 24 and 32 the largest change over the first eight eigenvalues in the control table was below $2\cdot10^{-12}$. This measures numerical convergence only.
* The [Fourier checks](fourier_check.py) test exact equal-spin spectra, angular conjugation, axis exchange and the inclusion of shared multiplets when the azimuthal weight decreases. [Independent projection](witness_check.py) reproduces both central trial quotients using the complex Jacobi matrices. The [transverse calculation](transverse.csv) checks invariant modes through a different differential expression.
* Profiles for numerical work use the [independent collocation solver](../../review/independent-2026-12-14/branch_check.py) at 80 decimal digits before saving floating-point Chebyshev coefficients. Increasing the background degree from 32 to 48 changes the first eight invariant levels in the 20 baseline examples by less than $8\cdot10^{-11}$ at fixed angular degree 20. [Background generation](backgrounds.py) records the collocation residuals, variation of $K$, and agreement between charge quadrature and endpoint formulas before rounding. The two proof runs read the saved polynomials as decimal data and enclose exact ODE solutions separately.

## 4. Reproduction and scope

Run in this directory with Python assertions enabled. For the **order-one certificates**, only python-flint (tested with 0.6.0) and the included data files are required.

~~~sh
python3 -B verify.py
~~~

The separate exact seed polynomial and the local perturbation series use SymPy 1.14.0.

~~~sh
python3 -B ../durkee_reall.py
python3 -B transverse_shift.py
~~~

To reproduce the numerical tables and figure, use NumPy 2.0.2, SciPy 1.13.1, mpmath 1.3.0, python-flint and Matplotlib 3.9.4. The first four commands are optional regenerations of saved inputs. Keep the original inputs for replay of the certificates.

~~~sh
python3 -B backgrounds.py --degree 32 --out profiles32.json
python3 -B backgrounds.py
python3 -B audit_generate.py
python3 -B fourier_profiles.py
python3 -B audit_ritz.py
python3 -B weyl.py
python3 -B transverse.py
python3 -B transverse_n4.py
python3 -B fourier_check.py
python3 -B witness_check.py
python3 -B plot.py
~~~

The proofs combine written analysis, rational polynomial identities and interval arithmetic. They have not been formalized in Lean or externally refereed. The next physical question is whether one can reconstruct admissible metric perturbations with specified boundary conditions. Nothing in these computations establishes an exterior, determines all perturbations, or resolves the global connectivity of the solution space.
