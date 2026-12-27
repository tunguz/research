# Global argument and the Cauchy identification

[Main statement, lines 125–166](../../paper/four_stage_audit/paper.tex#L125) ·
[Global argument](../../paper/four_stage_audit/global.tex) ·
[Independent checks of the constants](joins.py) · [Cylinder check](cylinder.py)

The quantitative claims below refer to the **same** initial cone and
incoming generator. This note audits the hand implications after the
numerical premises in [Stage 4](stage4.md). It also supplies details for the
two steps singled out in finding 3 of the previous [review](../four-stage-independent-2026-12-16/REPORT.md).
[Exact symbolic checks](flux.py) differentiate the null and spacelike
constraint errors, verify the wedge and projection identities and
check polynomial divisibility at every pair of contact corners. They
assume the stated field equations. The inequalities, smoothness,
continuation and causal arguments here require mathematical review.

## Geometric uniqueness in the construction

Use \(U=2u\) on the center, \(\psi=\phi/\sqrt2\) for the RT scalar
\(\phi\), \(b=\bar g\), \(d=b/g\) where the Bondi chart exists.
Then \({\rm Ric}=4d\psi\otimes d\psi\). This normalization matters in
both the radial constraints and the Cauchy theorem.

**Regular center.** For an analytic initial wave near the vertex the
majorant in [causal_proof, lines 37–75](../../output/verification/reduced/causal_proof.md#L37)
works for the two-sided collar. In particular \(2A_1\) is coefficientwise
contractive on the positive majorant, and \(b_r=2rA_2(gn^2)\).
The absolute zeroth-order terms in the wave equation cost at most
\((2+3)2+2=12\) times \(r e^{r^2V^2}V^3\). The common complex
neighborhood is needed only inside the untapered core. The integral
fixing the additive scalar constant includes the exterior taper and
is smooth in the parameter. At later regular vertices one uses smooth
one-sided fields and the parity induction in diagonal time. At each
odd order \(j\), the radial wave equation at power \(r^j\) kills the
odd scalar coefficient, since the time side starts two powers later,
and lower odd coefficients vanish. The radial metric equations then kill
the two odd metric coefficients. This holds to arbitrary finite order.
Even extension of a smooth half-line function with those jets is smooth,
and the regular metric coefficient divided by \(r^2\) after subtracting
its axial value is smooth and even by Taylor's integral formula.

**A direct smooth uniqueness argument.** Compare two smooth solutions
near a regular center at a common outgoing time \(u_0\), with the same
cone data and central proper-time gauge. Take a small cap where \(r\) is
a coordinate and \(b,g\) are finite. Write \(w=h_r\) and
\(n=A_1w=\int_0^1 xw(xr)\,dx\). In this chart
\[
 (\partial_u-b\partial_r)w=(2w-3n)b_r+2rgn^3,\quad
 g=\exp(2r^2A_1(n^2)),\quad b=A_0g.
\]
Every map on the right, including \(b_r\), is Lipschitz from bounded
continuous waves to the sup norm on any radial prefix in the cap.
The constants are uniform down to zero. Integrate the difference on
characteristics of the first solution. The extra transport term is
\((b_1-b_2)\partial_r w_2\), bounded by the same difference norm times
a finite derivative bound on this compact cap. Choose an outer cutoff
\(r_0-C(u-u_0)>0\) with \(C>\max b_i\). Backward characteristics
stay inside this shrinking cap, also from its axial endpoint. Thus the
prefix supremum \(e\) satisfies \(e(u)\le C'\int_{u_0}^u e\), giving
zero by Grönwall. The scalar shift follows from \(h_u(u,0)=w(u,0)\).
The shared incoming labels agree by ODE uniqueness. This proves
uniqueness in the smooth class even when only the starting vertex
was constructed by power series.

**Beyond the cap.** At positive radius set
\(\nu=r_u<0,\ \kappa=-\Omega^2/(4\nu)>0,\ \lambda=r_v=\kappa d\),
\(\zeta=r\psi_u,\ \vartheta=r\psi_v\) in double-null labels. The
regular evolution is [exterior_proof, lines 59–104](../../output/verification/reduced/exterior_proof.md#L59).
On a compact rectangle with inner generator in the shared solution,
recover \(-\nu\) by exponentiating the integral of \(2\kappa m/r^2\)
from that generator and integrate \(\zeta_v=-\nu\vartheta/r\).
On any bounded tube with positive lower bounds on \(r,-\nu,\kappa\)
these operations are Lipschitz in \((r,m,\kappa,\vartheta)\).
The four \(u\)-equations are therefore locally Lipschitz in the
uniform norm. Both \(d=0\) and \(d<0\) are allowed. In particular a
marginal sphere requires no use of \(1/\lambda\) or \(1/d\).
For the constraint errors \(L=r_v-\kappa d\) and
\(E=m_v-\vartheta^2/\kappa\), differentiating yields \(L_u=0\),
\(E_u=2\zeta^2(mL/r-E)/(r\nu)\). The zero initial errors persist.
Transverse jets match at an inner join by differentiating the same
evolution with common initial jets. The compact center comparison
and this rectangle comparison propagate equality from any common
slice a little farther on any common compact past. This proves
uniqueness on overlaps. Continuation throughout a specified region
still needs the a priori bounds there.

## From characteristic data to spacelike data

The analytic cap, smooth finite collar to \(V_0+1\) and continuation
of the free trace at \(V_0=1024\) in
[spacelike_proof, lines 18–140](../../output/verification/reduced/spacelike_proof.md#L18)
are compatible. The coefficient \(C_p\) and the mass entering the end
construction are bounded by one at \(R_0=1\). The small collar can
depend on uniform bounds after the taper has been fixed. Its size
has no lower numerical requirement. Extend only to the past and keep
the trace unchanged on an open overlap.

For the infinite quadrant, \(\delta r/(s+v)\) costs at most
\(\|\delta a\|_\infty\). The integral for \(Y=F_v\) costs
\(1/(2v^2)\) on a majorant \((v+s)^{-3}\). The estimates of
[spacelike_end, §§2–3](../../output/verification/reduced/spacelike_end.md#L71)
then act on bounded continuous functions, including the radius variation
in the denominator of \(d\). The new [end calculation](../escape-independent/exterior/end.py)
gives \(d\ge16245/16384,\) displacement below .027 and Lipschitz bound
below .171. Uniform margins permit differentiation in the parameter
by inversion of the linearized fixed-point equation. Regularity in
the labels follows by differentiation on compact rectangles. The
missing mass constraint has a homogeneous ordinary equation with
zero boundary value. On the graph \(s'= \lambda/a\), \(Nr=0\)
and \(dr/dv=2\lambda>0\). The differentiated estimates in §§5–6
apply at \(s\asymp v\), yielding \(F_s,F_v=O(r^{-2})\) there,
\(N\psi=O(r^{-3})\) and the stated spatial falloffs. Integration of
the flux toward spatial infinity gives the small ADM excess. Adding
this fixed excess to the future mass estimate would invalidate its
vanishing scaling.

## Why both inclusions in the maximal development hold

For the external input use [Ringström, §§2 and 10](https://people.kth.se/~hansr/mghd.pdf#page=6)
with vanishing potential and its scalar equal to \(2\psi\). The rotation
and quotient conclusion is also stated in the more general setting of
[Kommemi, Proposition 2.1, p. 26](https://arxiv.org/pdf/1107.0949#page=26).
The zero-charge, zero-mass real scalar sector suffices here. The argument
below derives the symmetry directly from geometric uniqueness, so no
charged-field extension or censorship theorem is required.

1. Glue the region between the spacelike slice and the cone to the
   union of regular compact characteristic pasts, taking interiors
   with regular center charts. The preceding uniqueness argument
   identifies overlaps. In the characteristic region both null
   coordinates are nonincreasing toward the past. A causal curve in
   a compact past triangle has limiting labels. At positive radius
   its angular total variation near a limit is bounded by a constant
   times the sum of label variations by the causal inequality. At the
   center the orbits shrink to a point. In the earlier region \(v\)
   decreases and the past coordinate \(s\) increases toward the
   past. The strictly increasing graph bounds this part by a compact
   piece and forces a single transverse crossing. Local Cauchy
   uniqueness attaches the past half of a smooth development across
   the slice. This gives a globally hyperbolic development embedded
   in the maximal one, fixing the data. Maximality gives this inclusion.
2. For each rotation, compose the initial embedding with it and apply
   the defining property of the maximal development. Compositions with
   the inverse rotation fix the slice and its future unit normal, hence
   have identity first jet there. Isometries commute with exponential
   maps, so this equality propagates along finite chains of normal
   neighborhoods throughout the connected development. This proves
   invertibility and the group law. In the same chains the value and
   differential depend smoothly on the rotation, first on the slice by
   construction, then on each successive neighborhood by the smooth
   exponential map. The scalar is preserved by uniqueness. The same
   first-jet argument applied to the embedding intertwines this action
   with the one on the constructed region. In particular its areal
   radius is the same in both developments.
3. Average a future timelike field over the compact group and normalize
   to bounded length in an invariant complete auxiliary metric. For
   completeness of an averaged metric, integrate the inequality
   between the root mean square and mean speed along an escaping path.
   Each rotated path leaves every compact set. The invariant vector
   field is complete. Its inextendible timelike orbits meet the
   Cauchy surface once. Smooth transversality gives a product with
   that slice. There is one regular axis, and away from it isotropy
   rules out angular mixed terms. The quotient slopes in
   [spacelike_proof, lines 212–224](../../output/verification/reduced/spacelike_proof.md#L212)
   are strictly ordered as graphs over the initial radius label \(y\),
   even if a constant-flow-time level ceases to be spacelike.
4. From a point in the Cauchy future, a past radial null ray must meet the Cauchy slice or the regular
   axis. Otherwise its radial lift is past-inextendible without a
   Cauchy intersection. For points beyond the added region, a past
   outgoing ray must meet the axis, since all outgoing rays from the
   slice are already accounted for through infinite radius. A past
   incoming ray must meet the slice and cross the prescribed cone
   once. On the axis take the incoming family and the point’s own emission time. Past incoming motion increases \(y\), precluding an earlier
   axial termination. Opposite families cross at most once because
   the derivative of the outgoing minus incoming time is positive at
   every zero. Smooth dependence and transverse intersections give
   emission time and cone label as coordinates. The incoming segment
   back to the cone attains every intermediate emission time by
   continuity and order. The outgoing segments back to the axis fill
   a compact triangle by the same argument, including regular axial
   endpoints. Incoming Raychaudhuri preserves \(r_u<0\). Thus this
   triangle is in the characteristic construction. Using a slightly
   later regular point puts the original point in its interior.
   This supplies the reverse inclusion without extending through
   an assumed singular endpoint.

These details address the citation concern at [global.tex, lines 338–368](../../paper/four_stage_audit/global.tex#L338).
They depend on the smooth Cauchy theorem, the regularity and local
arguments above, and ordinary differential geometry. They do not
machine-certify maximality.

## The global alternatives

**Which estimates are applicable.** Use the taper extension in
[window_taper](../../output/verification/reduced/window_taper.md). For
\(c=10^{-50}\) the available \(4\cdot10^{-86},4\cdot10^{-54}\) on
\(|pZ|,|pZ'|\) would not prove both are below \(c^2\). The cancellation
of \(7f(1)/2+f'(1)\), with the collar remainder and actual perturbation,
suffices to estimate the divided difference. The scalar shift fixes
compact support of \(h\), allowing \(r\psi\) a constant tail. The same
\(p,Z\) appear in the section and in that taper. No uniform size of the
local invariant graph in Stage 3 is invoked. The section calculation
determines the sign and normalization, and the signed induction gives
the numerical window. At its endpoints the first departure has \(n=44\).
As \(p\) tends to zero, \(n\) is unbounded. The closed covers include
equality at the lower end of the last step. Membership at zero requires
a separate argument.

**Negative and critical exteriors.** On a finite truncation, the inner
trace is fixed by characteristic uniqueness. The joint strip bounds
must hold at both incident strips on each knot. At \(x=\log(r/R)=0\)
the divided trace extends to \(W+2Q_x/5\). In the notation of
[the contact argument](../../paper/four_stage_audit/global.tex#L90),
\(D_i>0\) and division of the negative corner bound by \(1-z^{10}\)
retains strict negativity in the limit, since
\((1-z)/(1-z^{10})\to1/10\). At this moving boundary the derivative
of the quotient exists by smoothness. The outer incoming boundary is
itself characteristic. Thus the bound propagates on each truncation
and gives \(|Q|,|q|\le .35\) outside. On each finite prefix with
\(R>0\), the bound \(g\le C(1+r)^{.245}\) keeps the past of finite
points at finite labels. The core weak cut bound applies on its *own*
edge. It gives the required complete negative cut, even with the
weaker derivative estimate in [Stage 4](stage4.md).

For the negative future recheck [the decay proof](../../output/verification/reduced/negative_exterior.md#L205).
The prefix identities bound \(|q|\le m_*,k\le2m_*^2\) at a first
contact with an increasing envelope of \(|Q|\) of height \(m_*\).
The opposite-sign case uses \(2+3v-v^3\le4\) for \(v=|q|/m_*\).
The same-sign cost is bounded by \(6m_*^2+4m_*^4\). These imply the
upper log slope \(-1+8m_*^2\). Use \(4y/\sqrt{1+129y^2}\) with
\(y=(r+\epsilon)/(\delta+\sigma+r+\epsilon)\) at elapsed time
\(\sigma\ge0\). Its endpoint square \(8/65\) exceeds \(.35^2\).
Choose \(\delta\) first using bounded axial \(w\). The lower log slope
\(-1+(129/16)m_*^2\) is strictly larger. Retain \(\epsilon>0\)
through first contact to exclude the axis before passing to its limit.
This gives a bounded wave and sublinear growth of speed, with exponent
\(16/65\). Compact smooth continuation and exhaustion now apply for
arbitrarily long finite intervals.

* Incoming mass monotonicity and \(m_r=dq^2\) bound the spatial integral
  of \(q^2\). The positive lower bound on \(d\) applies also in the
  fixed prehistory by compactness and the exterior estimates.
  \((rq^3)_r=q^2(3Q-2q)\) first gives \(q^3=O(1/r)\). Incoming
  integration from compact initial \(w\) successively gives decay
  \(r^{-2},r^{-3}\log(2r),r^{-3}\) for \(w\), using the radial
  \(q\) identity between steps.
* If the spacetime decay exponent is \(a\), on the last half of the
  interval take \(A=1+\sigma/2\). The increasing bound on \(|Q|,|q|\)
  is \(C\min(xA^{-a},A^{-2a/3})\). Cubing it and integrating against
  \(x^{-2}dx\) on both sides of \(x=A^{a/3}\) costs \(O(A^{-7a/3})\).
  The foot is at radius at least \(r+\sigma/2\). Combining with the
  spatial tail gives the iteration \(1,7/3,3\). Radial integration
  gives \(M_B=O((1+\sigma)^{-3})\) and integrable sup norms of the
  time derivatives of \(g,b\).
* The causal inequality bounds \(|\dot r|,r|\dot\omega|,\dot U/2\)
  by \(E=g(b\dot U+\dot r)\). Its derivative has a factor \(\dot U\),
  so integration of the log energy is controlled even on nearly
  outgoing rays. At the axis \(\partial_U=U_{\mathcal T}^{-1}\partial_{\mathcal T}\)
  has matching continuous limits, which suffices to join the energy
  inequalities. An accumulation of crossings at a regular parameter
  forces zero spatial velocity and hence the central geodesic by
  uniqueness. On compact slabs this controls the Cartesian velocities.
  Bounded acceleration in a regular chart then gives limiting velocities
  at a putative finite affine endpoint. In the earlier end the
  differential inequality for \(\dot v^2\) in
  [the spacelike argument](../../paper/four_stage_audit/global.tex#L369)
  has integrable coefficients at infinity. Escape there also requires
  infinite affine time. All earlier cones escape and \(g_\infty\ge1\)
  gives unlimited future Bondi time on the negative branch.

At zero, uniqueness identifies every finite interior prefix with the
periodic solution up to the signed reflection. Its padded edge lies
strictly below .51. The radial equation for \(k\) then propagates
\(k\le.51\) outside. Integrating the lapse to radius 1 and then using
the mass bound on the remaining tail gives
\(2R\le U_{B,*}-U_B<6.34R^{.755}\), in initial units. The upper
constant uses \(3.02\exp(3.02\cdot.1522)/.755\). On each interior
phase interval \([jT+.08,(j+1)T-.08]\) the Stage 3 axial estimate
gives \(-R^2{\rm Scal}>7.88\). Since \(R\to0\) at finite central
proper time there can be no regular central endpoint. This does not
show visibility or decide extendibility beyond that endpoint.

## Trapping, escape and the order of limits

Keep the active [window scales](../../output/verification/reduced/window_mass.md)
\(i=n-4,\ C=3000,\ R=C R_i,\ V=2\cdot10^{17}\).
Earlier comparisons with \(n\ge96\) or \(i=n-10\) do not supply
the stated window. Here \(x=r/R,\ v_0=1/C\). The trigger, the
marginal sphere and the escaping wedge all refer to this same incoming
ray. Along it \(r_u<0\), so the earlier first marginal radius bounds
the later trapped radius from above. This yields a common lower bound
\(\alpha=.0028e^{-4T}/C\) in these units. The phase-sensitive lower
mass conversion in [leaves.py](leaves.py) is sharper.

By outgoing Raychaudhuri every escaping cut is strictly untrapped.
On the outer part of each such cut the two mass signs give
\(\alpha/2\le m(u,v_0)\le M_B(u)\le M_0\), with \(M_0\) the finite
launch mass in these units. Earlier cuts have greater radius at fixed
label. Compact continuation out to the limiting cut works on every
finite rectangle using \(r\ge\alpha\) and the regular inner trace.
If the limit reaches \(R_*>2M_0\) at a finite label, continue slightly
farther there with a slightly smaller strict margin. A first zero of
the expansion beyond it would require \(r=2m\le2M_0\). Moreover
\[
 \log(\kappa(0,v)/\kappa(u,v))\le 2M_0/(R_*-2M_0)
\]
on the outer region with this lower radius. Thus \(\lambda=\kappa d\)
is uniformly positive there. This proves openness, and at the last
escape limit all finite outer labels instead have radius at most
\(2M_0\). Later points have bounded radius by incoming monotonicity
and the initial bound for smaller labels. Causal order precludes a
signal from them to the escaping end.

For a wedge ending at any fixed \(B\ge1\), let \(\sigma\) denote the
last inner radius. The [flux identity](../../output/verification/reduced/exterior_transfer.md#L272)
cancels the moving-edge term. The remaining masses are bounded by
\(x/2\), except that the subtracted mass is bounded *below* by
\(\alpha/2\). For both \(f=q,Z\) the resulting bound is
\[
 B^{-2}\int bd f^2\,du\le
 1/\sigma-1/(2B)-\alpha/(2\sigma^2)\le1/(2\alpha)-1/(2B).
\]
There is no positive lower bound assumed for \(d\) at the inner end.
In [the projection](../../output/verification/reduced/exterior_transfer.md#L307)
the sign \(G_b\le0\) and increasing \(X=(1+1.5s)^{.54}\) discard the
moving term. \(X'\le.81<1\) ensures connected outgoing integrations.
The two integral kernels have the stated costs from integrating
\(e^{-2\xi}(1-e^{-\xi})\) and maximizing the same function. Solving
the two norm inequalities requires \(2C_W<1\). The independent
[cylinder bound](cylinder.py) absorbs the response quadratic into
\(U^2+.722 I^2\) by a positive determinant check. The negative
\(-U^2\) in the energy identity pays exactly the first term. The
early integral acts on the square root of the running bound, the late
one adds after squaring. The result below .009279 strictly improves
the .011 assumption on every finite escape interval.

If cylinder time \(t=\int b_1du\) were bounded, fix a finite label above
both \(4(1+\sup t)\) and \(4(2M_0+\sup t)\), also above \(V\). By
\(v\le4(t+x)\) it cannot reach the cylinder, and at the last escape
limit would exceed \(2M_0\) in radius. Thus \(t\) is unbounded and
\(g_\infty\ge b_1\) gives completeness. The following argument identifies
the mass measured there.

For each **fixed** positive member, the incoming pasts of all
postlaunch escaping points \(x\ge1\) have bounded \(q\), \(d\) bounded below and \(k=O_p(1/x)\).
Integrate \(dh/dx=-kq/x\) along the ray from compact initial \(h\).
The first \(O_p(1/x)\) bound controls \(\psi=h-q\) at the fixed
\(x_b=1/R\) in initial units. Integrating \((x\psi)_x=h\) radially
and returning along incoming rays first gives
\(q=O_p((1+\log x)/x)\), then \(h=O_p((1+\log x)/x^2)\), and
finally \(q=O_p(1/x), h=O_p(1/x^2)\). This last estimate also holds
on compact negative and critical prefixes. With \(z=1/x,\ F=x\psi\)
and \(H=x^2h\) the compactified equations in
[the end argument](../../output/verification/reduced/exterior_proof.md#L510)
are regular. Each spatial derivative of the radial integrals uses one
fewer derivative of \(H\), giving uniform transport estimates by
induction and smooth extension at \(z=0\) on compact escaping slabs.

At each fixed \(x\), \(b\ge b_1\) and the wedge bound give a vanishing
time average of \(dq^2\). Use a uniform bound for \(q^2\) from the
exterior comparison on \([1,x_b]\) and \(C_p/x^2\) beyond it.
This integrable majorant allows passage through \(\int_1^\infty dq^2\,dx=M_B-m_1\).
The cylinder mass has a limit by absolute integrability of
\(d_1(q_1^2-Z_1^2)\). Bondi mass has a limit by monotonicity. Therefore
these limits agree. No estimate uniform in \(p\) for decay has entered.
Only now use \(R_i/R_n=e^{4T}\) and
\(R_n/(R_0p^\gamma)=(\eta/t_n)^\gamma\). The upper bound uses
\(t_n\ge.0003322\) and gives a coefficient below 542130. For the
lower bound one **must** keep the phase paired with its radius.
On each of [994 leaves](leaves.py#L105) use \(t_n=\mu\cdot.0000151
\cdot x_{\rm phase}\), the upper endpoint of the amplitude coordinate,
\(\eta>1-1.12\cdot10^{-15}\) and \(\gamma>.37\). With \(B\) the
resulting lower base for \(\eta/t_n\) and \(D\) the lower bound on
stopping radius divided by \(R_n\), the check is
\((D^2/(2\cdot.02510)^2)^{50}B^{37}>1,\ B>1\).
This gives \(M_f/(R_0p^\gamma)>.02510\). The uniform \(\alpha/2\)
wedge floor by itself would lose this estimate.
