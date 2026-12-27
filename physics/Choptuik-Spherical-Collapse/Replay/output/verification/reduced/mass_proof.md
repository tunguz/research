# A positive mass law for the compact spherical family

**16 December 2026. Computer-assisted, conditional and unrefereed.**
[Verification](mass_proof.py) · [Report](mass_proof.json) · [Tests](../../../tests/test_reduced_mass_proof.py) · [Replay](replay.md)

For the fixed family below, every sufficiently small positive \(p\)
produces a strictly trapped sphere and has final Bondi mass \(M_f\)
satisfying
\[
 \boxed{ .0219\,p^\gamma < M_f(p)/R_0 < 652000\,p^\gamma },\qquad
 .37396071601257403408 < \gamma < .37396071601257412325 .
\]
Here \(R_0\) is the initial radius of the selected incoming ray.
All bounds use the same signed family parameter. In particular
\(\log(M_f/R_0)/\log p\to\gamma\) as \(p\downarrow0\).
The constants bound the mass over **all** phases and do not purport
to approximate its dependence on the phase. The argument gives no
numerical onset in \(p\).

| Implication | Verification used here |
|---|---|
| Positive small trajectory to launch | [Family proof](family_proof.md), [swept errors](mass_tubes.json) |
| Physical launch to regular restart | [Wave proof](wave_proof.md), [all 6,727 joins](wave_faces.ndjson.gz) |
| Physical restart to strict trapping | [Trapping proof](trapping_proof.md), [863 stopping faces](trapping_proof.json) |
| Earlier cone to limiting Bondi mass | [Exterior proof](exterior_proof.md), [trial and flux estimates](exterior_proof.json) |

## 1. Data and the choice of index

Take the [exact rising turn](section_proof.md) of the
[RT background](rt_proof.md). Use \(r\) in units of \(R_0\) on the
initial cone, \(h=(r\psi)_r\), \(w=h_r\). The direction is
\(Z=J_{\rm sec}W_1,\ W_1=2N_1+rN_1'\) for the
[refined dyadic trial](../../../plan/centre_cone/results/bondi_stage4_refined_mode.json).
The section subtracts the time and dilation directions so that
\(Z(0)=Z'(0)=0\). Use the
[specified two smooth cutoffs](../../../plan/centre_cone/bondi_stage4_smooth_family.md#initial-cone)
with \(c=10^{-50}\). Explicitly the wave is
\[
 w_p(r)=\chi(r)(w_*(r)+p Z(r))
      +(1-\chi(r))w_*(1)r^{-7/2}\Theta(r).
\]
The inner cutoff goes from one to zero on \([1+c,1+2c]\),
the outer on \([e^4,e^5]\). Terms with vanishing cutoff are omitted.
The [collar calculation](exterior_proof.md#2-initial-taper-and-all-outgoing-cones-through-launch)
includes the second endpoint of the inner cutoff. Fix
\(h_p(r)=-\int_r^\infty w_p(t)\,dt,\quad \psi_p=A_0h_p\).
This fixes a single scalar constant. It is \(h_p\) that vanishes
in the initial tail, while \(\psi_p\) may have a \(1/r\) term.
The radial constraints give positive \(g,\bar g\), regular initial
expansions and finite initial mass. The analytic center and
[smooth vertex construction](../../../plan/centre_cone/bondi_stage4_smooth_family.md#matching-and-regularity-at-the-initial-vertex)
apply because the data equal the analytic inner formula near zero.

Use the ordinary, unadjusted clock \(s=\log(R_0/R)\) along the
incoming ray starting at \(R_0\). Let \(T\) denote the **signed**
half-period, \(\mu\) the real growing multiplier of its signed
fixed-clock map, and \(\eta\) the coefficient of the projected
launch in the normalization of the [direct comparison](continuum_spectral.md).
The two removed directions contribute zero to that coefficient by
the left eigenfunctional identity. The shared enclosures are
\[
 T=1.72272620111391067\ldots,\quad
 |\mu-100.15346556405219474910905|<5.50\,10^{-14},
 \qquad |\eta-1|<2.32\,10^{-15}.
\]
Only relative decay compared with \(\mu\) is needed. The verified
complementary radius bound \(48.15\) suffices. No local graph,
classification of the other physical directions, or inner spectral
count enters this implication. The recorded upstream inventories
also contain checks for those separate claims.

Set \(t_j=\eta p\mu^j\), \(u_*=.0003322\), and take \(n\) minimal
with \(t_n\ge u_*\). For sufficiently small positive \(p\),
\[
 u_*/\mu\le t_{n-1}<u_*,\qquad
 x=t_{n-1}/.0000151\in[7/32,22],\qquad
 b_n=t_n=\mu(.0000151)x .
\]
In fact \((7/32)\mu<22\). This definition needs no trajectory
to have been constructed up to the \(n\)-th cut yet. The index
tends to infinity. Once the actual cuts exist their radii are
\(R_j=R_0e^{-jT}\) by definition, so
\[
 \gamma=T/\log\mu,\qquad R_n/R_0=(\eta p/b_n)^\gamma . \tag{1}
\]
The parameter \(t_j\) is a linear reference value. It is never
substituted for the true amplitude in an evolution equation.

## 2. A single member through all changes of chart

The [small-trajectory estimate](continuum_proof.md#5-separate-implication-for-the-positive-trajectory)
and [finite return construction](family_proof.md) work with smooth
solutions. One first chooses a sufficiently early offset for the
transient, then increases \(n\). The inequalities at the earlier
exterior cut \(i=n-4\) also hold with this choice, including all
preceding clocks. In taking the intersection of the finitely many
smallness conditions, fix the collar once, and include \(n\ge96\)
for the exterior. This gives a single positive, possibly ineffective
onset. Increasing \(n\) does not require choosing a new taper.

[The additional three transports](mass_tubes.py) observe every
successful tube **after** its integer propagation inequality has
passed and check the full matrix, field, forcing, jump and endpoint
records against [the previous comparison](kernels.md). The 3,612
channel updates give the following outward bounds.

| Quantity | Strict upper bound |
|---|---:|
| Unit weighted homogeneous peak | 38 |
| Forced, divided by the squared label | .000208 |
| Displacement of the corrected proposal | .000047642 |
| Displacement plus \((100+\text{forced peak})(6\,10^{-6})^2\) | .000048 |
| Cut constant plus linear peak plus \(10^{-11}\) times unit peak | \(4.26\,10^{-10}\) |

In particular the uniform bound used for comparing two exact
solutions on the way to \(iT\) holds **between** sections.
The independent family calculation bounds the normalized small
return coefficient by .00919, and the worst input to the signed
prefix comparison, including the ordinary \(10^{-14}\) reserve,
uses less than .901 of its own allowance. The two precursor depths
are alternative bounds for the same physical solution by uniqueness.
Taking their minimum is legitimate separately in each group.

To see that the complete initial cone and the interior construction
define one solution, consider a bounded outgoing time interval
prior to the marginal point. Every radial constraint for the
interior integrates from the axis. Every backward incoming foot
remains inside the initial ray, including the outer foot itself.
The radius pullback in [the wave proof](wave_proof.md) is strictly
increasing. At a physical reset label each incoming ray by its
current areal radius divided by the outer radius. This fixes the
outer label one. The central times of the two charts are related by
a positive smooth change and the scalar constant is inherited at
the common cone. The two reconstructions satisfy the same equations
and initial trace. Local uniqueness identifies them wherever
both charts apply. Undo the temporary scalar reflection, including
its sign on both scalar derivatives, before using the exterior history.

The prefix, affine suffix and its split patches change only the
polynomial comparison. They require no physical relaunch. The marginal
calculation then relabels once more by radius on the restart. Its inner
clock follows the ray at restart label .1. Its **outer** label one
is still the ray chosen on the initial cone. At the seam the core
supplies the incoming null derivatives and the annulus propagates
both constraints. This remains a regular null chart through zero
outgoing expansion, where using the radius as a coordinate would
fail. The exterior can be attached on the other side of the outer
ray using the same time conversion. The radial and time equations
of [the finite-rectangle proof](exterior_proof.md#1-finite-characteristic-evolution)
have this trace by uniqueness. The transverse derivatives satisfy
the differentiated equations with identical initial data. At
\(iT\), measuring lengths in \(3000R_i\) gives this ray the label
\(v_0=1/3000\) on the escaping launch. This identifies the two
uses of its radius and mass without any extension through a
large-radius exterior after trapping.

## 3. A lower bound retaining the amplitude of each leaf

At the outer endpoint of every accepted leaf the [new null sweep](trapping_proof.md)
gives \(J=rr_v<0\) and a positive lower bound \(S_I\) on \(r^2\) in
restart units. Along the incoming generator \(J_z=-\Omega^2/4<0\)
and \(r_z<0\). Thus the radius at the unique previous zero strictly
exceeds the stopping radius. With \(E_I\) the true mean density lower
bound, including signed error, and \(\tau_I\) the larger endpoint
of the affine clock on this same closed leaf,
\[
 r_A/R_n>E_Ie^{-\tau_I}\sqrt{S_I}.
\]
The rational calculation gives \(r_A>.002816473R_n\).
On an escaping cut, monotonicity first radially and then along this
same ray up to its zero gives \(M_B\ge m(u,v_0)\ge r_A/2\).
This persists in the limit. The sign of the mass flux on the
already trapped segment is immaterial.

There is a substantially stronger bound in the original units.
If the group is \([l,h]\) and the leaf covers
\([j/d,(j+1)/d]\) of it, let \(x_I=l+(h-l)(j+1)/d\).
Write \(e=2.32\,10^{-15}\), let \(\mu_+\) be the upper multiplier
endpoint and let \(\gamma_-\) be the lower exponent endpoint.
The base of the power below is greater than one even at \(x_I=22\).
By (1) the guaranteed coefficient on this leaf is
\[
 B_I=\frac{E_I\sqrt{S_I}}2
       \exp\!\left(-\tau_I+\gamma_-\log
             \frac{1-e}{\mu_+(.0000151)x_I}\right).
\]
The checker evaluates these 863 expressions with 320-bit Arb from
the binary64 endpoints interpreted as exact dyadic numbers. It
rechecks the closed cover and compares each exponential attenuation
to the order-23 rational Taylor bound independently. The minimum
of the coefficients rounded **down** to \(10^{-12}\) is
.021917187690, attained by the bound for group 6, \(j=8,d=32\).
This is a minimum of certified lower bounds. It does not locate
the physical minimum of a mass profile.

## 4. Upper bound and fixed-member limit

A uniform estimate through \(iT=(n-4)T\) on the same incoming edge
bounds the errors in \(Q=rh_r,\ q=r\psi_r,\ k=g/\bar g-1\) by
\((1.7\,10^{-7},8.5\,10^{-8},1.1\,10^{-6})\).
Here is a second check of the clock conversion in
[the edge calculation](family_proof.md#4-matched-radius-throughout-the-earlier-history).
Use the swept log-density and scalar bound \(e_0=38(3.09)u_*/\mu_-^4\)
where \(\mu_-\) is the lower multiplier endpoint. The normalized
wave multiplier \(E/L^2\) costs three log errors, one from the mean
and two from the local density. The combined checker uses all three
and the actual upper endpoint for \(T\) in
\[
 d_w=e_0\{\exp(.516+2.2(T+e_0)+3e_0)+134+168\}
             +13(\exp(3e_0)-1).
\]
It verifies that this wave error and
\(1.65(\exp((3.84+d_w/4)d_w)-1)\) fit the recorded transfer
bounds before comparing them to the exterior assumptions.
The [exterior proof](exterior_proof.md) then gives the following steps.

1. Continue the initial exterior through this launch on finite
   truncations, using the exact contact polynomials at the inner
   edge and the radial constraints. The resulting outgoing cone
   reaches arbitrarily large radius.
2. A one-sided comparison on 4,096 logarithmic intervals controls
   the incoming field on the settled domain through log radius 8.
   Propagation farther out bounds the difference from the first
   harmonic on the launch by .000405. It is important here that
   \(3000>e^8\).
3. The marginal radius from §3 exceeds the required
   \(.0028R_n\). In the new units the virial estimate thus uses
   \(\alpha=.0028e^{-4T}/3000\). Projection and the absolute
   harmonic integral over fourteen periods give
   \(Y_1=q_1^2-\frac12\log(1-2m_1)<.011176<.014\) at unit
   cylinder radius on every escaping cut.
4. For this member the escaping cylinder time is unbounded.
   The original compact \(h\) gives an integrable spatial majorant
   for \(q^2\). At each fixed radius the virial integral gives
   vanishing time average of the mass density. Dominated convergence
   after radial integration shows that the cylinder and Bondi mass
   limits agree. No uniform-in-\(p\) convergence rate is needed.

Using the unrounded cylinder bound \(Y_+\) and \(1-2m_1\ge e^{-2Y_+}\)
gives \(M_f/R_i\le 1500(1-e^{-2Y_+})<33.16\).
With \(\gamma_+\) the upper exponent endpoint and \(b_n\ge u_*\),
\[
 \frac{M_f}{R_0p^\gamma}
 <33.16\,e^{4T}\left(\frac{1+e}{u_*}\right)^{\gamma_+}
 <651864 .
\]
Rounding this up to 652000 and the lower constant down to .0219
proves the displayed mass bounds. Subtracting \(\gamma\log p\)
from \(\log(M_f/R_0)\) leaves a bounded quantity, proving the
limit. No assertion about a constant or periodic leading factor,
negative-side dispersion or a global classification of threshold
data follows here.

## Replay and qualifications

~~~sh
.venv/bin/python -B output/verification/reduced/mass_proof.py
.venv/bin/python -B output/verification/reduced/mass_proof.py --upstream --rebuild --workers 10
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced*proof.py
~~~

The short check authenticates the input records, inspects the component
ledgers and recomputes their numerical implications and joins.
The rebuild regenerates the three early error transports, family
estimates, post-cut jumps and continuation bounds, annular calculation
and exterior comparison. It needs the local proposals, nodal ledger
and field streams described in [replay](replay.md). The upstream
option adds the [continuum](continuum_proof.md) and
[kernel](kernels.md) inspections. Separate commands regenerate
the upstream enclosures and comparison matrices. A digest establishes
identity of recorded inputs subject to collision resistance.

This is a computer-assisted mathematical argument. Its analytic
parts require review, including PDE continuation, operator estimates
and the null and limiting arguments. The numerical calculations
assume the integer, FLINT/Arb, interval and compiler semantics
described in the linked checks. The certificates use shared input
polynomials, previously checked comparison inequalities and some
common numerical routines. They do not constitute a formal proof.
