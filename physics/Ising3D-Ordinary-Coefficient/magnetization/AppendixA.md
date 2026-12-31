# Uniform response to a positive field

[Theorem A.1](../LaTeX/main.tex#L1498-L1765) is
`Magnetization.AppendixA.response_estimate` in
[AppendixA.lean](Magnetization/AppendixA.lean). It proves

$$
0 \le \Delta(h) \le C h^{1/5}\log(e/h)^{2/5}
\quad (0<h\le1)
$$

with one constant for every finite ferromagnetic coupling. The supremum
in Lean uses $y=e^{-4K}$. [Coupling](Magnetization/Coupling.lean)
proves the equality with the supremum over $K\ge0$. The main coefficient
theorem in [Results](Magnetization/Results.lean) uses this proof.

## From factorial currents to the variance test

The [current proof guide](RandomCurrents.md) maps each current event and
normalization to Lean. [RCMain](Magnetization/RCMain.lean) specializes
the identities to tori of side $L=2(N+2)$. The index starts at zero, so
the proof covers all even sides from four onwards. The ghost is the
extra vertex `none`. A diagonal pair of marks cancels.

* [RCUnit](Magnetization/RCUnit.lean) keeps one ghost-edge unit and
  gives the total weight bound. [RCExchange](Magnetization/RCExchange.lean)
  gives an involution on labelled copies. [RCSwitch](Magnetization/RCSwitch.lean)
  applies the Li, Li, Qi and Sun (LLQS) switching lemma to identify the
  disconnected sector with the covariance after normalization.
* [RCCovariance](Magnetization/RCCovariance.lean) sums the disjoint
  ghost and marked components to obtain $\Gamma(i,j)=\sum_T w_{ij}(T)D(T)$.
  [RCEntrance](Magnetization/RCEntrance.lean) proves the identity for
  each marked component by stopping a path at first entrance.
* [RCIdentification](Magnetization/RCIdentification.lean) proves both
  $D(T)=\sum_S\sqrt{p_S q_S}$ and the conditional two-spin identity for
  the actual vacuum-current probabilities. Its identification of the
  two-copy coefficients uses uniqueness of the component recursions.
  [RCCoefficient](Magnetization/RCCoefficient.lean) verifies the
  labelled weight for each connected even total current.
* [CurrentTests](Magnetization/CurrentTests.lean) gives
  $m_L D(T)\le\sqrt{\operatorname{Var}(b\cdot\sigma)}$ for **every**
  real vector supported on $T$ with sum one, including signed weights.
  It also combines this inequality with the finite Green form.
  For the chosen shell lists, [CurrentTorus](Magnetization/CurrentTorus.lean)
  uses the same current probabilities through the proved identities
  `RC.D_eq_miss` and `RC.w_eq_mass`. [Hellinger](Magnetization/Hellinger.lean)
  performs the two Cauchy–Schwarz steps.

## Fourier analysis on all even tori

[FourierFiniteDefs](Magnetization/FourierFiniteDefs.lean) fixes the
positive nearest-neighbor Laplacian. [FourierQuadEnergy](Magnetization/FourierQuadEnergy.lean)
counts each undirected bond once in its energy. Convolution with the
real kernel `green` defines `solve`. The [inverse identities](Magnetization/FourierFiniteInverse.lean)
hold on both sides, subtract the spatial average, kill constant sources
and give a mean-zero solution. This determines $\mathcal L^+$ uniquely.

[Gaussian](Magnetization/Gaussian.lean) extends the LLQS reflection
proof of Gaussian domination to a uniform field.
[FourierQuad](Magnetization/FourierQuad.lean) applies it to the
gradient of the Green potential. The theorem `mgf` bounds the exponential
moment of any mean-zero tilt. The second-moment proof uses symmetrized
tilts. Translation invariance separates the spatial average in
[FourierQuadVar](Magnetization/FourierQuadVar.lean). For every real
$b$, $K>0$ and real field, `Fourier.infrared` proves

$$
\operatorname{Var}(b\cdot\sigma)
\le K^{-1} b^\top\mathcal L^+ b + \frac{\chi_L}{L^3}\left(\sum_i b_i\right)^2 .
$$

At positive field, `RC.torus_chi` gives $0\le h\chi_L\le m_L\le1$.
Thus the constant term tends to zero for fixed total mass, even before
using convergence of $\chi_L$.

## The Green integral and decay

[FourierDefs](Magnetization/FourierDefs.lean) defines the complex integral
with volume normalization $(2\pi)^{-3}$ on $[-\pi,\pi]^3$. The
[finite kernel](Magnetization/FourierFinite.lean) has exactly the centered
mesh representation with the zero term omitted. The convention for
division by zero implements that omission. The [symbol bound](Magnetization/FourierDenom.lean)
gives an integrable inverse-square majorant.

[FourierMesh](Magnetization/FourierMesh.lean) partitions the zone into
cells and uses dominated convergence. The normalized sum of absolute
values over $0<\lVert k\rVert_\infty\le\epsilon$ is at most
$6\epsilon/\pi$, uniformly in the side length. The unnormalized integral
of the absolute value on the excluded ball is at most $6\pi^2\epsilon$.
[Fourier](Magnetization/Fourier.lean) proves convergence of the actual
inverse entries for **all** positive side lengths. [FourierWeights](Magnetization/FourierWeights.lean)
also proves reality of the integral and the limiting infrared upper
bound for every fixed finitely supported real test. Periodization adds
the weights when multiple sites have the same image.

[FourierDecayCoeff](Magnetization/FourierDecayCoeff.lean) evaluates the
one-dimensional coefficient by the Poisson kernel. The answer is
$e^{-|d|\alpha}/(2\sinh\alpha)$ after normalization.
[FourierDecayCosh](Magnetization/FourierDecayCosh.lean) proves the
two-sided comparison of $\alpha$ with the transverse sup norm.
[FourierDecay](Magnetization/FourierDecay.lean) chooses a longest
coordinate and integrates the remaining radial bound to give
$|\mathcal D(x)|\le C/(1+\lVert x\rVert_\infty)$.

## Passage to the field estimate

[FourierConnections](Magnetization/FourierConnections.lean) takes the
volume limit at fixed field and fixed integer radius $R\ge1$. Only
finitely many displacements occur, so one eventual Green bound works
even if the selected path depends on the torus. The indicator of the
cube controls short connections. A separate empirical test on the first
$R+1$ shells controls each long connection. The mass bound cancels
$m_L$. [TorusField](Magnetization/TorusField.lean) identifies the
susceptibility limit. The resulting `AppendixA.susceptibility_radius`
retains both factors $K^{-1}$ and $K^{-1/2}$ with a universal constant.
The radius and field comparison below apply to both proofs.

[Audit.lean](Audit.lean) traverses the proof of `main_theorem` and checks
that it reaches switching, the unit mass calculation, the variance
test, and the finite and infinite Fourier results. It also checks that
the alternative dyadic proof is absent from that dependency chain.

## Alternative proof with an explicit constant

The entry point for this proof is [`response_upper`](Magnetization/Response.lean). It
uses the magnetization and spontaneous magnetization of Li, Li, Qi and
Sun (LLQS). The theorem gives one constant for every finite
ferromagnetic coupling and every field in $(0,1]$. The companion
theorem `response_upper_explicit` gives

$$
m(K,h)-m(K,0^+) \le 7\,200\,000\,000\,h^{1/5}\log(e/h)^{2/5}.
$$

This constant comes from successive upper bounds and has not been
optimized.

The proof uses finite expansions of paired spins for the component
identities, and translated flows on dyadic tori for the infrared
estimate. These choices preserve the field exponent and logarithmic
correction in the manuscript.

### The finite spin expansion

Write $Z_A(h)$ for the unnormalized spin sum on $A$, and $Z_A(h;u)$
for the same sum with spins fixed to $u$ on $T$. In this section $A$
and $S$ list real sites only. The unnormalized $Z_A(h)$ equals
$2^{|A|}$ times the vacuum partition sum on the graph with its ghost.
Likewise $U_S$ below denotes `SpinGraph.ghost`, which equals
$2^{2|S|}$ times the connected double-current mass `RC.U` by
[`U_eq_ghost`](Magnetization/RCIdentification.lean). The factors
cancel in each normalized probability.

For two copies with opposite fields, expand site and edge factors as one plus

$$
e^{h(\sigma_i-\tau_i)}-1,\qquad
e^{K(\sigma_i\sigma_j+\tau_i\tau_j)}-1.
$$

Every selected site is a disagreement in a nonzero term. Across every
selected edge, the agreement status is constant. Let $S$ be the union
of the selected-edge components containing at least one selected site.
Then $S$ misses $T$, and on $S$ the second spin is the negative of the
first. The sum over the two spins on $S$ gives a weight $U_S$ independent
of $u$. After the other edges are summed, the remaining sites carry
two independent zero-field systems. This proves

$$
Z_A(h;u) Z_A(-h;u)
 = \sum_{S\subseteq A\setminus T} U_S Z_{A\setminus S}(0;u)^2.
$$

[Cluster](Magnetization/Cluster.lean) proves the general component
expansion. [Ghost](Magnetization/Ghost.lean) proves this identity.
[SpinPositive](Magnetization/SpinPositive.lean) proves nonnegativity
after the spin sum. Individual expanded factors can have either sign.

For two distinct marked sites, the unnormalized covariance equals four
times the determinant of the table of their joint weights. Spin reversal
and the two-copy identity give the covariance formula in
[Paired](Magnetization/Paired.lean). Expanding
one of the remaining zero-field sums at the component of the first
mark yields the weighted missed-connection decomposition in
[SpinCovariance](Magnetization/SpinCovariance.lean). In a single copy
the term linear in the field on this component gives the mass bound,
by [Link](Magnetization/Link.lean).

For the variance test, set $T=\varnothing$ in the displayed identity.
Spin reversal gives $Z_A(-h)=Z_A(h)$, so the quantities

$$
p_A(S)=\frac{U_S Z_{A\setminus S}(0)^2}{Z_A(h)^2}
$$

sum to one. The factor $D_T$ in the decomposition has the Hellinger
affinity form

$$
D_T=\sum_{S\subseteq A\setminus T}\sqrt{p_A(S)\,p_{A\setminus T}(S)}.
$$

[CopyLaw](Magnetization/CopyLaw.lean) instantiates
[Hellinger](Magnetization/Hellinger.lean) with these laws, and
[PathVariance](Magnetization/PathVariance.lean) identifies the variance
of the empirical average. If $X_T$ is the average spin on the chosen
path, this gives $m_L D_T \le \sqrt{\mathrm{Var}(X_T)}$.
[CurrentTorus](Magnetization/CurrentTorus.lean) connects the component
sums to the finite-volume susceptibility.

### Translated flows on dyadic tori

[Gaussian](Magnetization/Gaussian.lean) extends the LLQS reflection
argument to a uniform external field. [FieldEnergy](Magnetization/FieldEnergy.lean)
then gives the second-moment bound for the divergence of an edge flow
$g$,

$$
K\,\mathbb E\left[\left(\sum_x \sigma_x\,\mathrm{div}\, g(x)\right)^2\right]
 \le \sum_{x,i} g(x,i)^2.
$$

On a torus of side $L=2^k$ the LLQS unit flow has divergence
$\delta_0-L^{-3}$. Translate one copy to each site of the test list and
add them. Their pairwise overlaps are bounded by
$10000/(1+\lVert x-y\rVert_\infty)$ for points in a cube of radius
$R$ with $4R<L$. [FlowOverlap](Magnetization/FlowOverlap.lean)
bounds each interaction by the total absolute mass at the smaller
scale times the largest flow at the larger scale. The supports are
disjoint when both scales are too small to span the displacement.

The resulting spin sum is centered by the spatial average of each
configuration. [Centered](Magnetization/Centered.lean) restores the
constant mode exactly. For a test list of size $b$, it contributes
$b^2 \chi_L/L^3$ to the variance. [Infrared](Magnetization/Infrared.lean)
combines these identities. [TorusField](Magnetization/TorusField.lean)
proves convergence of the even-torus susceptibility at each positive
field by termwise differentiation and geometric domination using the
LLQS moment series. Thus the correction vanishes at fixed radius
along the dyadic subsequence.

### Choice of radius and integration

[Connections](Magnetization/Connections.lean) tests the cube indicator
for short connections. For each long connection it tests the average
of spins at successive shells. The mass bound cancels the factor $m_L$
in the variance estimate. [ColdField](Magnetization/ColdField.lean)
takes the volume limit. For every $K>0$, $h>0$ and positive integer $R$,
the theorem `Magnetization.susceptibility_radius` retains the coupling dependence

$$
h\,\partial_h m(K,h) \le
10^7\frac{hR^2}{K}+200\sqrt{\frac{\log(eR)}{KR}}.
$$

For $K\ge 1/6$, this gives the uniform estimate

$$
h\,\partial_h m(K,h)
\le 60\,000\,000\left(hR^2+\sqrt{\log(eR)/R}\right).
$$

With $\ell=\log(e/h)$, [Radius](Magnetization/Radius.lean) chooses
$R=\lceil h^{-2/5}\ell^{1/5}\rceil$ and bounds the parenthesis by
$8h^{1/5}\ell^{2/5}$ for $h\le 1$. [Field](Magnetization/Field.lean)
uses the derivative of $h^{1/5}(\ell^{2/5}+2)$ as a majorant, using
$\ell\ge 1$.
The right-hand limit of the magnetization at zero finishes this step.
For $K\le 1/6$, [HotField](Magnetization/HotField.lean) proves
$m(K,h)\le 7h$ by summing the non-backtracking path estimate.
