# A driven exterior to every order in horizon amplitude

## What the construction gives

Use units $\mathrm{Ric}=-4g$ and the spherical cover with fixed primitive angles. Take the **full** equal-spin extremal Kerr–AdS metric at
$$
 s=r_+^2=(n+1)(n+6)/10,\qquad n\in\{0,1,4\}.
$$
Let $\epsilon$ parametrize any analytic curve of normalized horizon data through this seed in the [local bifurcation theorem](../../../BIFURCATION.md), with the indicated constant change of units from $\Lambda=-1$. The derivative of the curve may include changes of both Kerr parameters.

**Claim.** There is a stationary biaxial formal solution in $\epsilon$ of the vacuum Einstein equations, with these horizon data, on the exterior from the degenerate horizon to deformed conformal infinity. Each coefficient is an actual field at every finite exterior radius, analytic at the future horizon in Gaussian null coordinates. In a second, outer chart the compactified coefficients have finite limits and expansions in integer powers of the squared defining function and its logarithm. The conformal source is an **output**. At every finite order $m$ this gives a solution modulo $O(\epsilon^{m+1})$, with the charts related to that order on an overlap. Orders here count ordinary power series coefficients, without factorials.

This is a perturbative existence assertion. It supplies no radius of convergence in $\epsilon$, no family of exact black holes at nonzero amplitude and no solvability theorem for a preassigned boundary metric. The proof uses the [seed nonresonance calculation](../local_seeds.md), including its exact arithmetic checks. It is a mathematical argument outside Lean.

## 1. Angular finiteness

At each fixed order in $\epsilon$ the horizon tensors have only finitely many $U(2)$ types for the **seed** action on $S^3$. Here a finite type sum means a finite direct sum of irreducible representations including their multiplicities in the given tensor bundle. Indeed, in the volume coordinate $\mu$, use $W=G'''/G$ and the horizon equations in the normalization of the bifurcation theorem,
$$
 QW''+4Q'W'+(28G-6)W=0,\qquad G'''=GW,\qquad Q''=-2+6G.
$$
At order $i>0$ the first equation for $W_i$ is the seed Jacobi equation with polynomial forcing from lower orders, since $W_0=0$. Expand against the complete Jacobi basis with weight $(1-\mu^2)^3$. Smoothness removes boundary terms and every coefficient outside the forcing degrees and the kernel degree $n$ vanishes. Compatibility in the kernel is automatic because the curve consists of horizon solutions. Thus $W_i,G_i,Q_i$ are polynomial by induction, including the constants of integration. The fixed zeros of $Q$ allow polynomial division by $1-\mu^2$.

In the [section reconstruction](../../../GEOMETRY.md) the seed $G,P,Q/(1-\mu^2)$ are positive constants. Series division by them or integration of $\omega'=k/(GP^2)$ preserves polynomial coefficients. Changing to primitive angles uses constants on each section. Thus the angular entries and the coefficients of $h,F$ are polynomial, and the radial metric entry can have simple endpoint poles. To see finiteness for tensors as opposed to coordinate components, write $z_i=r_i e^{i\phi_i}$ in $\mathbb C^2$, $r_i^2=(1\pm\mu)/2$. Angular one-forms have the smooth factors $r_i^2 d\phi_i=\mathrm{Im}(\bar z_i dz_i)$, and the mixed angular metric entry is divisible by both $r_i^2$. Replace a diagonal entry $f_i d\phi_i^2$ by $(f_i/r_i^2)|dz_i|^2$ and subtract its radial contribution. The remaining $d\mu^2$ poles cancel by the smooth polar conditions at the two axes. The resulting restrictions of polynomial tensors have finite type. This also identifies the homogeneous seed action in the fixed angle charts.

## 2. First solve at the horizon as a double series

Write
$$
 g=2\,dv\,d\rho+\rho^2 F\,dv^2+2\rho h_i\,dv\,dx^i+q_{ij}dx^i dx^j .
$$
Fix the cut and boost gauge by prescribing $\mathrm{tr}_{q(0)}\partial_\rho q(0)$ equal to the positive seed constant in [the Gaussian null comparison](../families.md#2-match-the-gaussian-null-gauges). Use the given data for $H=(F,h,q)$ at $\rho=0$.

Apply the [Einstein recursion](../local.md#gauge-and-einstein-recursion) at each radial order $p\ge1$ over power series in $\epsilon$. The constant metric rescaling between the two cosmological units preserves this recursion after rescaling the affine coordinate. At $p=1$ the trace is prescribed. For $p>1$ the $\rho\rho$ row fixes it. The $\rho i,\rho v$ rows eliminate the one-form and scalar, leaving the trace-free angular equation. Identify the trace-free bundles by formal projection from the seed. At each family order its diagonal operator, up to invertible seed factors, is
$$
 \mathcal O_K^{(2)}\big|_{\rm seed}-p(p+1).
$$
On invariant tensors this has zero kernel for **every** positive integer $p$ at the three stated seeds. Self-adjoint ellipticity gives existence as well as uniqueness. Terms from varying this operator use lower family orders at the same $p$. The contracted Bianchi identity supplies the remaining rows, coefficient by coefficient as in the recursion. This constructs all coefficients $H_{i,p}$. At $i=0$ these are the Taylor coefficients of the full seed by uniqueness.

For fixed $i$ the types needed are bounded **independently of $p$**. One way to see this is to assign each positive-order horizon tensor its family order as weight. Allow tensor products of their types of total weight at most $i$ and the trivial type. This is a finite list. All seed linear operations commute with $U(2)$, including differentiation as a tensor operation using the seed connection. Projectors to isotypic spaces preserve torus invariance, so the inverse on invariant sections preserves this list by uniqueness. Products and contractions at positive orders respect the weight bound. Inverse metrics expanded around the seed use just these operations. Induction in radial order and then in family order at each radial order proves the bound. On $S^3=U(2)/U(1)$ each type has finite multiplicity, since an equivariant map from an irreducible representation to sections is determined by evaluation at one point. Consequently at fixed $i$ the whole radial series takes values in a finite-dimensional space.

## 3. Convergence in radius at fixed family order

Induct on $i$. At order $i>0$ use the linearization about the **full exterior seed** with forcing from previously constructed fields. Take the $vv,vi,ij$ rows divided by $\rho^2,\rho,1$. The rescaling argument in [the radial uniqueness proof](../families.md#3-flat-radial-variations-cannot-hide-lower-order-exterior-data) makes these analytic in the weighted derivatives $\rho\partial_\rho$ at zero. Their coefficient of $(\rho\partial_\rho)^2 H_i$ is
$$
 -\frac{D}{2b\rho^2}I,\qquad
 D=\frac{(x-s)^2(x+1+2s)}{x},\quad b=x+\frac{s^2(1+2s)}x,\quad
 d\rho=\frac{dx}{2\sqrt b},\quad \rho(s)=0 .
$$
It has a nonzero limit and never vanishes at finite $x>s$. On the finite type sum the system is therefore
$$
 \rho u'=A(\rho)u+f(\rho),\qquad u=(H_i,\rho\partial_\rho H_i)
$$
with analytic coefficients at zero. The formal Taylor solution just constructed converges. Indeed for large $k$, $\|(kI-A(0))^{-1}\|\le 2/k$. Pick $r$ inside the analytic radius of $A,f$. The recurrence bounds $\|u_k\|r^k$ by $2/k$ times
$\sum_{l\ge1}\|A_l\|r^l\max_{j<k}\|u_j\|r^j+\|f_k\|r^k$.
This gives a uniform bound on the weighted coefficients by induction after a finite starting segment. Possible low resonances were already dealt with by solving the complete Einstein recursion.

The other Einstein rows vanish by analyticity and their Taylor coefficients, using radial weights to clear any negative powers. Ordinary linear continuation now gives analytic fields throughout every finite exterior interval. Analytic continuation also keeps all constraints zero. This proves the induction. Moreover a smooth homogeneous difference in this gauge with zero horizon data and prescribed first trace is flat and vanishes by the same radial uniqueness proof, even without assuming finite angular support for the difference.

## 4. The outer chart and the induced source

On an outer collar put the seed in nonrotating Fefferman–Graham coordinates
$$
 g=\frac{dt^2}{4t^2}+\frac{\gamma(t)}t,\qquad t\downarrow0 .
$$
Here $t$ is radial, and $T$ is boundary time. The seed is analytic in $t$ after compactification. Indeed $g_{xx}=1/(4D)$ in the static radial chart, so $d\log t=-dx/\sqrt D$ and $tx\to1$ fixes an analytic change in $1/x$ near zero. The seed change of chart uses radial translations of time and of the central Hopf angle, and a rigid Hopf shift proportional to time. It preserves angular finiteness.

At order $i$ enforce the same radial gauge by a stationary equivariant vector field $V$ on $t>0$. In the Lie derivative of the seed the $tt$ entry is $(\partial_t V^t-V^t/t)/(2t^2)$ and the $ta$ entry is $\partial_a V^t/(4t^2)+\gamma^{\rm seed}_{ab}\partial_t V^b/t$. Thus two successive integrations with zero initial gauge data on a fixed interior cut remove the unwanted entries, including known lower-order terms. They preserve finite angular type and are regular for every $t>0$ in the collar. The change of charts is required on a finite overlap only.

Write $L=t\gamma^{-1}\partial_t\gamma$, $\dot{}=t\partial_t$. The [tangential Einstein equations](../nonlinear/branches/degree4/boundary.md#a-nonlinear-scalar-identity) in mixed form are
$$
 \dot\gamma=\gamma L,\qquad
 2\dot L=4L+t\,\mathrm{Ric}(\gamma)^\sharp+(\mathrm{tr}L)(I-L).
$$
These follow by using the outward shape operator $I-L$, or from the [Fefferman–Graham equations of de Haro, Skenderis and Solodukhin, (2.5)](https://arxiv.org/pdf/hep-th/0002230#page=7) with the corresponding curvature convention. The radial constraints already hold on the collar.

At family order $i$ the system for $(\gamma_i,L_i)$ has analytic linear part with limiting matrix
$$
 M:(h,l)\longmapsto(\gamma_{\rm cyl}l,\;2l+\tfrac12(\mathrm{tr}l)I).
$$
Here $\gamma_{\rm cyl}$ is the round Lorentzian seed cylinder. One can work on all mixed tensors in the second slot and all covariant tensors in the first, so the displayed map is well defined before imposing symmetry. It is semisimple with roots $0,2,4$. The forcing is $O(t(1+|\log t|)^N)$ by induction, since lower $\gamma$ coefficients are bounded, lower $L$ coefficients vanish to this order of decay, and the cut Ricci term carries $t$. Angular differentiation is bounded on the finite spaces in use.

In $-\log t$ the limiting semigroup $e^{-uM}$ is bounded for $u\ge0$. The coefficient error and forcing are integrable. Variation of constants and Grönwall therefore give bounded solutions. Projecting to roots $2,4$ then gives $L_i=O(t(1+|\log t|)^N)$, and integrating the first equation gives a finite limit for $\gamma_i$. For the full expansion, diagonalize the constant part and integrate $(t\partial_t-\lambda)v=t^k P(\log t)$ term by term. This gives powers times polynomials in $\log t$, increasing the log degree for $k=\lambda$. The remainder estimate follows by the same integration. An $O(t^{k+1}(1+|\log t|)^N)$ remainder keeps this order up to one extra log and a homogeneous term proportional to $t^\lambda$, retained when $\lambda\le k$. The variable part of the matrix carries a factor $t$, so the solution through order $k-1$ determines the effective forcing through order $k$. Iterating gives the expansion to arbitrary order. This completes the outer induction.

In particular the output source is the formal Lorentzian metric $\gamma(0,\epsilon)$ modulo conformal and boundary coordinate choices. The [linear response](../response.md) and [full source calculation](../source_shape/) constrain it already at order one. Requiring a smooth compactification without logarithms would impose an additional condition. No estimate above is uniform in family order, which is the main gap between this result and an actual deformed-boundary black hole.
