# A two-sided threshold on the fixed compact family

**16 December 2026. Computer-assisted argument, unrefereed.**
[Join checker](threshold_proof.py) · [Record](threshold_proof.json) ·
[Tests](../../../tests/test_reduced_threshold_proof.py) · [Reproduction](replay.md)

## Statement

In spherical symmetry, consider the complete outgoing
[characteristic data](causal_proof.md#1-one-initial-cone) with the exact
rising RT profile plus \(pZ\) through the collar of width \(10^{-50}\),
initial radius unit \(R_0\), and the fixed compact taper of \(h_r\).
There exists an \(\varepsilon>0\) such that the following three
statements hold, subject to the mathematical and arithmetic premises below.

| Parameter | Development of the complete data |
|---|---|
| \(-\varepsilon<p<0\) | Regular, untrapped and future causally geodesically complete. Every point can send a null ray to infinity. The scalar tends uniformly to zero and \(M_B=O((1+t-t_w)^{-3})\) after the weak cut. |
| \(p=0\) | Exact RT interior up to a finite central proper time. The scalar curvature is unbounded at the center. Every earlier cone reaches infinity and the elapsed Bondi time is finite. |
| \(0<p<\varepsilon\) | A strictly trapped sphere, a black-hole region and its event horizon, future-complete null infinity and \(.0219\,p^\gamma<M_f/R_0<652000\,p^\gamma\). |

Here \(t\) is half central proper time in initial radius units, \(t_w\)
depends on the negative member, \(M_B\) is Bondi mass, and \(M_f\)
is its limit along escaping cones. The exponent satisfies
\[
 .37396071601257403408<\gamma=T/\log\mu<.37396071601257412325.
\]
The local Stage 3 graph crosses this family at 0. This is the unique
common boundary of the two open parameter intervals in the theorem.
The conclusion about spacetime outcomes is global. The parameter
interval is local, and its width here is existential.

## 1. Which sign is physical?

Use [the verified background](rt_proof.md) and the
[dominant direction](source_proof.md) of the signed fixed-clock
half-return. The growing functional is \(\Lambda\), normalized on the
eigenvector. In the notation of [the physical section](section_proof.md),
\(Z=P_s W_1\) uses both time and ray corrections. The two gauge
eigenvalues are \(1,\rho^{-1}<3\), and
\[
 \eta=\Lambda\mathcal J Z=\Lambda\mathcal J W_1,\qquad
 |\eta-1|<2.32\,10^{-15},\qquad
 |\mu-100.15346556405219474910905|\le5.50\,10^{-14}.
\]
The datum on the whole collar is exactly \(f+pZ\), with unchanged
turn and slope. For the [local graph](continuum_proof.md) use
\(w=f+h_s+uZ,\ \ell_s h_s=0,\ \ell_s=\Lambda\mathcal J/\eta\).
In these coordinates the graph is \(u=\mathfrak h(h_s)\) and
\(\mathfrak h(0)=0\). On this particular line its defining function
is **exactly \(p\)**. Choosing a different normalization of the
defining covector would change its derivative.

The two outcome calculations can instead start directly with the
one-real-trajectory estimate. In the orientation restored after
\(j\) signed returns its leading term is \(t_j=\eta p\mu^j\).
The same real positive \(\eta,\mu\) apply to both signs.
The physical generator is the incoming ray from \(R_0\), with
\(s=\log(R_0/R)\), \(R_j=R_0 e^{-jT}\). A reflection changes both
scalar derivatives and preserves all metric quantities. It never
interchanges the two choices of \(p\). The physical radius clock
identifies the true section even when the proposed polynomial clocks
differ. The graph theorem is needed for the local codimension claim.
Existence of a dispersing side or the position of a black-hole
boundary is not a hypothesis of the graph construction.

## 2. Coverage of a punctured interval

Put \(d_p=.0000151\). On each side let \(n\) be the first index with
\(|t_n|\ge U\) using its own row of the table. Take \(|p|\) small
enough for \(n\ge1\). Then \(u=|t_{n-1}|\in[U/\mu,U)\).

| Side | \(U\) | Closed range checked for \(x=u/d_p\) | Groups |
|---|---:|---:|---:|
| Negative | .0003624 | \([15/64,24]\) | 14 |
| Positive | .0003322 | \([7/32,22]\) | 47 |

For either range \([a,b]\), the checker verifies \(U=bd_p\) and
\(a\mu_+<b\), including multiplier uncertainty. The groups cover
the entire closed range with matching endpoints. The corresponding
intervals \([U/(\eta\mu^n), U/(\eta\mu^{n-1})]\) abut for every \(n\).
The endpoints can use either valid enclosure. This is why a finite
calculation covers arbitrarily small nonzero parameters. It does not
require a limit along any chosen phase sequence.

The early regular evolution is the same initial value problem on
every prefix. In particular the transient estimate for entry divided
by \(u_j^2\) in weighted wave units has the form
\[
 C_1+C_2(80/\mu)^j/u_j,\qquad u_j=|t_j|.
\]
Choose \(K_0\) large enough relative to \(C_1\), then fix the number
of applications of \(K\mapsto\max(1,.8K)\) needed to reach one.
Start at \(i=n-k\) with \(k\) fixed sufficiently large to stay in
the small regime through these applications. Since
\(U\mu^{-k}\le u_i\le U\mu^{1-k}\), increasing \(n\) now makes the
transient uniformly small. The two [positive](family_proof.md)
and [negative](negative_family.md) signed reset proofs each give
a price below \(.015K<.02(.8K)\) on their respective clock windows.
All prior qualitative smallness choices are made before letting
\(n\) grow. The positive side also needs \(n\ge96\).
There are finitely many resulting smallness restrictions, including
the initial taper and graph neighborhood. Their intersection contains
one parameter interval about zero.

## 3. The negative side uses the original exterior

1. [Reconstruct the negative cut](negative_cut.md) on \(0\le u\le U\).
   The linear term has the negative sign. The interpolation variable
   increases with magnitude. [Four preceding returns](negative_family.md)
   give the reflected initial wave errors at each of the 14 launches.
   Including an extra ordinary \(10^{-14}\), the worst ratio is
   below .974597. The calculation also supplies **one** 516-strip
   trace enclosure usable on every preceding return, independently
   of their number.
2. [Propagate the actual interior](negative_core.md). The reflected
   targets, nonconstant radial weight, group endpoints and initial
   prices are identical on both sides of the restart. The 120 prefix
   slabs and 3,580 group slabs cover all 112 real parameter cells.
   Across the 117,920 accepted steps the constrained fields and
   directed transport inequalities give regularity through the
   weak cone \(R_w>0\). The inner bound is
   \(\sup_{r\le R_w}|r h_r|\le .1087528\) even with the exterior
   enlargement. The separate \(R_w\|h_r\|_\infty<.793065\) also
   yields a regular vertex by a cubic comparison.
3. [Attach the exterior](negative_exterior.md) from the initial cone.
   At every reset the incoming labels are monotone and the outer
   label stays on the original characteristic. On a larger moving
   cone both the radial constraints and the backward characteristic
   feet of the inner problem use only that problem's initial segment.
   Uniqueness on regular truncations identifies the two solutions.
   The edge values \(q,k,Q\) used by the contact calculation are
   dimensionless. The checker joins the preceding history and every
   one of the 126 post-launch blocks by their own ordered hashes,
   with the two orientations covered by the strip requirements.
   The [initial bound](causal_proof.md#initial-divided-difference)
   is .0077 against .02 allowed. The strict contact calculation on
   finite truncations and the continuation argument give
   \(\sup_{r\ge R_w}|r h_r|\le.35\) on the same cut.
4. Thus the **whole** weak cone satisfies the dispersion criterion.
   With \(\sigma=t-t_w\), a suitable member-dependent \(\delta>0\)
   and \(y=r/(\delta+\sigma+r)\), the
   [barrier](negative_exterior.md#4-a-direct-bound-for-the-physical-wave)
   \(V=4y/\sqrt{1+129y^2}\) gives the axis and bulk estimate
   \[
    |h_r|\le 4/\sqrt{(\delta+\sigma+r)^2+129r^2}.
   \]
   In using first contact keep \(r+\epsilon\) in place of \(r\) in
   \(y\) until the end. This prevents a missed contact at the axis.
   The two time-decay improvements and the incoming mass identity
   give \(M_B=O((1+\sigma)^{-3})\). The
   [causal argument](causal_proof.md#4-completeness-on-the-negative-side)
   includes the entire pre-dispersion slab and geodesics passing through
   the center. The smooth end and mass flux identify zero final mass
   with radiation of the full initial Bondi mass.

No assertion that an arbitrary small core disperses for every exterior
is used. The selected weak time can vary between adjacent groups.
Every valid choice proves the same future outcome for the given data.

## 4. Critical and positive members

At \(p=0\) the radius-clock RT solution applies for every finite
prefix. The [direct optical computation](causal_proof.md#2-an-independent-check-on-the-entire-critical-edge)
uses 32,768 closed phase cells, the same contact strips and no
negative departure. In units \(R_0=1\) it gives
\[
 U_* - U\le 2R,\qquad
 2R\le U_{B,*}-U_B<6.34R^{.755}.
\]
On the interior phase interval of every half-echo the center
satisfies \(-R^2\mathrm{Scal}>7.88\). Hence the regular center
ends at finite proper time. Every earlier cone reaches the smooth
asymptotic end. This makes no claim about null rays from the singularity
or about evolution beyond it.

For \(p>0\) use [the mass proof](mass_proof.md). The 863 closed
leaves cover every positive group. The outer ray reaches a first
marginal sphere with \(r_A>.002816473R_n\) and then strict trapping.
The [escaping-cone argument](exterior_proof.md) gives an event
horizon and future-complete null infinity for this end. The Bondi
mass is bounded below by the marginal mass and above via the earlier
launch on that same member. Converting both bounds to the original
units gives the two constants in the statement. No assumption about
the negative future enters that calculation.

Taking the closure of the two outcome sets **relative to this parameter
interval**, their intersection is exactly \(\{0\}\). This proves
the claimed threshold. In particular no continuity of the final mass
map at a singular development, monotonicity in the family parameter,
or global stability of a neighborhood of solutions is needed.

## Scope of verification

The [short check](threshold_proof.py) authenticates the records,
rechecks the numerical interfaces and reads the compact ledgers.
The [replay instructions](replay.md) distinguish that from
reconstruction of the polynomial inequalities and interval transports.
The negative calculations share the dyadic proposals, code for some
interval operations, the verified RT input, trial direction and early
comparisons. They recompute their own signed residuals, physical
windows, enclosures and transport inequalities. The threshold argument
assumes the [arithmetic model](machine_kernel.md) and the analytic
arguments in the linked proofs. The latter require mathematical review.
This is not formal verification.

The statement above concerns the characteristic family. The separate
[spacelike realization](spacelike_proof.md) and [explicit parameter
window](spacelike_window.md) extend it to spacelike data with
\(-3.39\cdot10^{-90}\le p\le3.11\cdot10^{-90}\). Other choices of incoming radiation
can change the outcome. There is no classification of the entire
graph by global outcome, or assertion of a periodic leading mass
coefficient.
