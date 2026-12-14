# A quantitative exclusion for six exterior candidates with free angular shifts

**Result.** On the two joining surfaces of the [branch search](../README.md), there are explicit sets of inner and outer wall data for which the fourth Legendre coefficient of the mean-curvature jump obeys
$$
 \begin{array}{lll}
 \tau=-6:& [\operatorname{tr}K_+-\operatorname{tr}K_-]_4>0.25,\\
 \tau=+4:& [\operatorname{tr}K_+-\operatorname{tr}K_-]_4<-0.10.
 \end{array}
$$
Here $+$ denotes the outer side, with **both** normals directed toward infinity and AdS radius one. This is a nonlinear estimate over the entire angular interval. It puts no restrictions on the angular frame dragging $V,W$ or on the torus shear $H$. They cancel from the formula before any estimate. No reflection assumption is made on perturbations.

The outer sets contain all six saved $44\times10$ interpolants, separate convex mixtures of their fitted wall fields, and finite perturbations as specified below. The exact limiting data of the two [certified horizons](../../../../spectrum/audit.md) lie strictly inside their corresponding inner sets. This also supplies a necessary condition on any smooth solution at sufficiently deep cuts. The result is local in the wall data. **We have no proof that all candidate Einstein solutions enter the outer sets, or that an exact horizon collar stays in its inner set out to the selected finite cut.** The calculation does not validate a numerical Einstein solve as an exact solution.

## 1. A moment identity without the angular shifts

Use a stationary circular chart with a timelike constant-$u$ wall, $\mu\in[-1,1]$, $q=1-\mu^2$ and $u$ increasing outward. Let $G$ be the Lorentzian three-Killing Gram matrix and $h$ the positive orthogonal base metric. Define
$$
 h=A^{-2}du^2+h_{\mu\mu}(d\mu+q c\,du)^2,\quad
 S=\tfrac12\log(-\det G\,h_{\mu\mu}),\quad
 R=\partial_u S,\quad U=\partial_\mu S.
$$
Here $A>0$ is the inverse radial lapse, **different** from the metric coefficient called $A$ in the [solver notation](../../method.md). Use the same angular labels on each side, fixed by the horizon volume coordinate and its specified transport. Smoothness at the rods gives regular $A,R,c,U$. In the solver's frame $-\det G=N^2 b F q$, independent of $W,V,H$ without any smallness condition.

The normal is $A(\partial_u-qc\,\partial_\mu)$ on the quotient and the volume density is $e^S/A$. Differentiating the normal flux gives
$$
 \operatorname{tr}K=A\big(R-(q c)'-q c U\big),
$$
with prime denoting $\partial_\mu$. This identity also follows by horizontal lift if the Killing coordinates have been shifted by functions on the base.

Put $\langle f\rangle=\tfrac12\int_{-1}^1 f\,d\mu$, $\|f\|_2^2=\langle f^2\rangle$, $[f]_j=(2j+1)\langle P_j f\rangle$ and $P=P_4$. Integrate by parts using $q(\pm1)=0$ and $qP'=(20/9)(P_3-P_5)$. With $X=AR$, $Z=A c$ and $J=P q(A'-A U)$ the result is
$$
 \boxed{[\operatorname{tr}K]_4=\mathcal L+9\langle cJ\rangle,\qquad
 \mathcal L=[X]_4+\tfrac{20}{7}[Z]_3-\tfrac{20}{11}[Z]_5.} \tag{1}
$$
In particular, $\big|[\operatorname{tr}K]_4-\mathcal L\big|\le 9\|c\|_2\|J\|_2$. A large derivative of $c$ need not spoil the estimate. It is absorbed by integration by parts.

For a quick test independent of the fitted centers, let $\epsilon=+1$ at $-6$ and $-1$ at $+4$. If $\epsilon[\operatorname{tr}K_-]_4<0.152$ or $0.102$ respectively, a successful exterior with $\|c_+\|_2\le0.03$ and $\|J_+\|_2\le0.30$ must have
$$
 \epsilon\mathcal L_+ < 0.233\quad(-6),\qquad
 \epsilon\mathcal L_+ < 0.183\quad(+4).
$$
These are conditions on a chart adapted to a fixed wall. The scalar trace itself is intrinsic to the embedding, but its decomposition and angular moments depend on the coordinate choices. The shift $q c$ is a meridional shift on the two-dimensional base, unrelated to $V$.

## 2. Explicit neighborhoods of the numerical candidates

[The center file](tube.json) lists four Chebyshev series in order $A,R,c,U$ for each side, with integer coefficients divided by $10^{10}$ and with the full constant coefficient. Each center has degree at most 28. For a fixed $\tau$ take the single **inside** center for the inner side. On the outer side one may choose **each field independently** from the convex hull of its three center functions, using constant weights. Write the resulting functions as $A_0,R_0,c_0,U_0$ and $\delta$ for actual value minus center. The permitted errors are

| Side | $\|\delta A\|_\infty$ | $\|\delta R\|_2$ | $\|\delta c\|_2$ | $\|\delta U\|_2$ | $\|Pq(\delta A)'\|_2$ |
|---|---:|---:|---:|---:|---:|
| Outer | 0.010 | 0.003 | 0.00150 | 0.010 | 0.050 |
| Inner | 0.003 | 0.001 | 0.00025 | 0.010 | 0.050 |

The inequalities include equality. All four functions may contain extra harmonics. Even if the clocks differ, a constant rescaling of time adds a constant to $S$ and leaves $R,U$ unchanged.

Here are verified bounds for the centers. $M,B,C,D,J_0$ in the table bound $\|A_0\|_\infty,\|R_0\|_2,\|c_0\|_2,\|U_0\|_2,\|Pq(A_0'-A_0 U_0)\|_2$, respectively.

| Side | $\tau$ | $M$ | $B$ | $C$ | $D$ | $J_0$ | $\epsilon\mathcal L_0$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Outer | −6 | 7 | 0.67 | 0.017 | 0.11 | 0.160 | $>0.646$ |
| Outer | +4 | 5.1 | 0.90 | 0.019 | 0.06 | 0.082 | $>0.394$ |
| Inner | −6 | 4 | 1.001 | 0.00002 | 0.11 | 0.056 | $<0.120$ |
| Inner | +4 | 4 | 1.001 | 0.00002 | 0.11 | 0.056 | $<0.070$ |

Each expression inside a norm is affine in any one field when the others are fixed. Thus independent mixing requires only the $3^4=81$ choices of vertices. The [checker](tube.py) uses the sum of absolute Chebyshev coefficients for $M$ and integrates all polynomial products by their exact monomial moments in ball arithmetic. Vertex bounds on the signed $\mathcal L_0$ propagate by separate affinity.

Write $a,r,d,v,f$ for the five error bounds in table order. Since $9\|P\|_2=3$, $9\|qP'\|_2<10$ and $\|qP\|_\infty\le1$, (1) implies
$$
 \begin{aligned}
 |[\operatorname{tr}K]_4-\mathcal L_0|
 &\le 3\{aB+(M+a)r\}+10\{aC+(M+a)d\}\\
 &\quad+9(C+d)\{J_0+f+aD+(M+a)v\}.
 \end{aligned}
$$
This uses the full nonlinear products, including all cross errors. The outer bounds are $0.2368598$ and $0.18543265$. The inner bound is less than $0.031382$ for both. Subtracting the two sides in the signed direction gives gaps exceeding $0.2577$ and $0.1071$ respectively, proving the stated conservative bounds.

## 3. Membership of the saved exterior interpolants

[The archive](tube.npz) saves the six $44\times10$ solutions restricted to the six metric fields needed for the trace, plus the squared background radius $s$. Arrays **n0,n1,n2** are for $-6$ and **p0,p1,p2** for $+4$, with **ns,ps** for the radial constants. Every binary64 entry is interpreted as an exact dyadic. The interpolation nodes here are the ideal Chebyshev nodes in the [solver definition](../../solve.py), with exact depths $36/5$ and $27/4$ respectively. There is no assumption about the rounding of the floating-point differentiation matrices used to find the arrays.

Write $\alpha,j,d,n,b,\ell$ for the six array fields in order. At $z=e^{-D}$ use $y=sz/(1-z)$, $x=s+y$, $k=y+1+3s$, $u=\log y$. In this paragraph $d$ is the third array field. Direct substitution into [the metric](../../deturck.py) gives
$$
 \begin{aligned}
 A&=\left(\frac{x}{4k}\left(e^\alpha-\frac{q d^2e^{-j}}{k}\right)\right)^{-1/2},
 &c&=d e^{-j}/k,\\
 R&=1+\frac{y}{2x}+\frac{y}{2k}+\tfrac12\partial_u(n+b+2j+q\ell),
 &U&=\tfrac12\partial_\mu(n+b+2j+q\ell).
 \end{aligned}
$$
The checker forms the derivative at the left endpoint of the 44th-degree radial interpolant using the Lobatto differentiation row scaled by $2(1-z)/D$. The angular transform uses the discrete Chebyshev sum on the 20 reflected roots, the third field odd and the others even. It then checks all $\mu$ by parity and 512 subintervals of $[0,1]$. A polynomial on an interval is translated and scaled to $[-1,1]$ and enclosed using its constant coefficient and the sum of absolute values of the other coefficients. For $A,c$ it encloses differences at the midpoint plus derivative bounds times the half-width, and checks the lapse denominator is positive.

Over all six interpolants the uniform errors in the order of the neighborhood table are below $8\cdot10^{-5}$, $3\cdot10^{-10}$, $1.3\cdot10^{-6}$, $2\cdot10^{-10}$ and $0.0035$. These bounds compare the exact interpolated fields with the fitted centers. They do **not** estimate discretization errors relative to unknown Einstein solutions.

## 4. Membership at the exact horizon limit

On the inner side use the [joining graph](../../method.md#2-geometry-of-the-inner-cut) and $u=\log(\rho/\rho_{\rm cut}(\mu))$, where $\rho_{\rm cut}$ is a constant times $\Gamma(\mu)$. This is the logarithmic static near-horizon radius up to an additive constant. We assume a smooth stationary horizon collar giving the specified near-horizon limit, with the usual smooth rod factorizations. At fixed normalized volume label $\mu$, the limiting base metric has radial coefficient $\Gamma$ and zero mixed term. The induced volume density is proportional to $e^u\sqrt{\Gamma}$ since the section volume density is constant in $\mu$. Thus, with $\Gamma=G_{\rm warp}/4$,
$$
 A_*=2/\sqrt{G_{\rm warp}},\qquad R_*=1,\qquad
 c_*=0,\qquad U_*=\frac{G_{\rm warp}'}{2G_{\rm warp}}.
$$
Here $G_{\rm warp}$ denotes the scalar warp, distinct from the Killing Gram matrix. Smooth convergence in the rescaled stationary collar implies convergence in the displayed norms. This follows by evaluating the smooth horizon expansion at $\rho=\rho_{\rm cut}e^u$ after the corresponding constant time dilation. The projected metric and its regularized determinants have nondegenerate limits. At an axis the factor $q$ in $-\det G$ cancels the reciprocal factor in $h_{\mu\mu}$.

The checker reruns the [horizon contraction](../../../../spectrum/audit_existence.py). It uses the resulting $10^{-9}$ uniform bounds for the warp and its first derivative relative to the supplied polynomial. It proves $G_{\rm warp}>0.12$ and $A_0>3$. The polynomial residuals $G_{\rm warp}A_0^2-4$ and $2G_{\rm warp}U_0-G_{\rm warp}'$ give uniform errors in $A_*,U_*$. The identity $A_*'=-A_*U_*$ gives the derivative estimate. All five bounds for the inner neighborhood hold strictly. The limiting fourth moments independently satisfy
$$
 0.119270 < [A_*]_4 < 0.119272\quad(-6),\qquad
 -0.069971 < [A_*]_4 < -0.069969\quad(+4).
$$
For these moments, with nominal warp $g$, expand $(1-r)^{-1/2}$ through order 40 at $r=1-g/g(0)$. The absolute coefficient sum of $r$ is less than $0.51$, and the binomial coefficients are bounded by one. Integrate the polynomial exactly with ball enclosures and bound the geometric tail and warp error.

Consequently, for each smooth collar the inner bounds persist at sufficiently deep cuts. At these cuts an actual exterior would have to leave the stated outer neighborhoods in the chosen comparison gauges. A solution-dependent depth is allowed. No uniform depth estimate follows. In particular the finite-cut inner reference in [the fit comparisons](tube.csv) uses the numerical Taylor solution, for which there is no certified remainder out to the wall. We also do not assert that a putative global exterior must resemble any of the numerical outer branches.

## Reproduction

From this directory run **python3 -B tube.py** with NumPy, python-flint and assertions enabled. This checks the horizon enclosures, the full interpolant inclusions and the signed inequalities. The metric identities and regularity argument are written mathematics outside Lean.

The optional **python3 -B tube.py --fit** uses the [parent numerical dependencies](../../README.md#reproduce). It repeats the two refinements from [the saved coarse roots](../hunt_roots.npz), refits the degree-28 centers on 48 angular nodes, recomputes comparisons on 80 independent angular nodes and replaces **tube.json**, **tube.npz**, **tube.csv** before rerunning the proof checks. The floating-point fit and auxiliary quadrature are separate from the interval proof.
