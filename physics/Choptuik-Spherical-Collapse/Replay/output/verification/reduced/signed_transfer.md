# From the signed residuals to the trapped ray

The [family](family_proof.md), [wave](wave_proof.md) and
[annular](trapping_proof.md) proofs now give an independent check of
this transfer, with a stronger lower radius and a separate jump ledger.

The implication here starts with a **single smooth member** of the
[compact family](../../../plan/centre_cone/bondi_stage4_smooth_family.md#initial-cone).
It uses the linear and small-trajectory estimates in [entry](entry.md) and
the numerical enclosures specified below. It ends at a marginal sphere
followed by a strictly trapped sphere on the original incoming generator.
It does not require a limiting nonlinear branch, a common physical restart
time for different parameters, or a derivative bound on the transported
wave error.

The [additional checker](signed_transfer.py) covers the changes of
parameter interval, the three reflected templates, the affine speeds and
the conversion of all 863 terminal cells to a physical radius.
Its [record](signed_transfer.json) gives a second lower bound
\(R_b/R_n>.0110799503\) using exact rational sums. The reported theorem
still uses \(R_b/R_n>.01\). The [terminal calculation](terminal.py) must
separately establish the sign in every cell.

## The two clocks and the differential inequality

Use the launching radius as unit and \(v\) equal to the initial areal
radius on each incoming ray. Let \(u\) be the label reaching the axis,
\(a=1-u=e^{-\tau}\), \(y=(v-u)/a\), \(L=r_v\), \(C=L(\tau,0)\).
At the axis \(dU/du=2C\) for central proper time \(U\), since
\(r_U=-\bar g/2\) and \(\bar g(0)=1\). Put
\(A_i f(y)=\int_0^1 x^i f(xy)\,dx\), \(H=(r\psi)_r\),
\(Z=\log L\), \(M=L H_y\). The constraints give
\[
 K=A_0L,\quad R=yK,\quad r=aR,\quad W=M/L,\quad
 N=a\psi_r=A_1(KW)/K^2,
\quad g=\exp(2y^2 A_1(KN^2L)),\quad
 d=a\bar g_r=2y A_2(K^2gN^2L)/K^2 .
\]
Along a fixed incoming ray \(D=\partial_\tau-(1-y)\partial_y\).
Differentiate \(r_U\) in \(v\) and use \(M=aL^2 H_r\) in the scalar
equation. The two terms with \(CdM\) cancel, giving
\[
 DZ=-Cd,\qquad DM+M=CL^2N(2RgN^2-3d).
\]
Thus \(M\) alone has damping. With \(E=K(1)\) the physical radius clock
is \(s=\tau-\log E\), \(s_\tau=C\bar g(1)/E>0\), where \(\bar g(1)\)
denotes the value at the **outer label**. The physical radial coordinate
and wave in the new radius unit are \(X=R/E\), \(w=EM/L^2\).
At launch \(L=1\), \(M=w\). At each fixed \(s=T\) section use the
outgoing radius as the new unit and change the wave sign once. This
is an exact scalar symmetry. Both scalar derivatives change sign and
the metric stays fixed. Relabelling by \(X\) sends \(v=1\) to \(X=1\).
Inductively all these returns follow the incoming ray from \(R_0\).
The label origins are reset at the physical sections only.

The right sides are smooth maps of continuous \(Z,M\) on bounded sets.
There \(L,K\) have positive lower bounds. Characteristic composition by
\(1-(1-y)e^{-h}\) and the damping have norm at most one. Short-time
Picard iteration therefore has a lifetime controlled by the sup bound.
Differentiation uses \(\partial_y^j A_i=A_{i+j}\partial_y^j\) and the
foot derivative \(e^{-h}\). At each order the highest derivatives enter
linearly with bounded coefficients. Successive Grönwall estimates give
smooth continuation on any finite covered interval. The radial map
has \(X_y=L/E>0\) and covers the full closed unit interval. Reconstruction
agrees with the regular Bondi solution by uniqueness, with the scalar
constant inherited from the initial cone. See the
[ray derivation](../../../plan/centre_cone/bondi_stage4_ray_labels.md#evolution-in-a-fixed-incoming-ray-label).

For a reference \(l,m,w_p,k,n,g_p,d_p\), use the first five defects in
the equations for \(k,lw_p,k^2n,g_p,k^2d_p\), in integrated form. To
check the conversion in the [polynomial products](../../../plan/centre_cone/bondi_stage4_late_products.py),
write \(F=(yk)'\). Then
\[
 (y\partial_y+2)(k^2n)=k^2yn'+2kFn.
\]
The same identity holds for \(d_p\). Invert by \(A_1\), whose norm is
\(1/2\). The two right sides \(kw_p\) and \(2yk^2lg_p n^2\)
integrate to \(A_1(kw_p)\) and \(2yA_2(k^2lg_p n^2)\).
The metric equation requires its axis defect as well as its primitive.
The inverse of \(I-\int_0^y 2xkn^2l\,(\cdot)\,dx\) applied to one
is \(\exp(2y^2 A_1(kn^2l))\). Positivity bounds the error by this
factor times the uniform integrated defect. For dual or corrected
coefficients use the absolute kernel instead.

At the polynomial state reconstruct the constraints from \(l,m\).
In the difference of scalar sources first group the terms multiplying
\(N-n\) as \(2yKg(N^2+Nn+n^2)-3d\). The remaining terms are
\(2yn^3[g(K-k)+k(g-g_p)]-3n(d-d_p)\).
This is the forcing calculation in
[gain_model](../../../plan/centre_cone/bondi_stage4_ray_labels.py).
The density evolution defect is divided by \(l\). For the remaining
state change integrate the derivative of the undamped source on the
straight **log-density and \(M\)** segment. The
[signed kernel](../audit/signed/kernel.md) includes variation of \(C\),
the local term from \(L^2\) and both moving primitive limits. In its first
cell the singular-looking integral is bounded by replacing
\(R(x)/R(y)^2\) by \(xK(x)/(y^2K(y)^2)\) and using
\(\int_0^y x/y^2\,dx=1/2\). The proof requires that the supplied field
boxes cover this whole segment, as in the
[constraint comparison](../audit/signed/comparison.md).

## Jumps, origins and first contact

The [origin update](../../../plan/centre_cone/bondi_stage4_shape_weight.py)
stores a pair of bounds \(a_b\) per initial label cell \(b\). If the
new polynomial has lower density \(\ell\) and its face differs from the
preceding one by \(d_L<\ell\), first add
\((d_L/(\ell-d_L),d_M)\). Both densities exceed or equal \(\ell-d_L\).
Only the proposal jumps. An auxiliary change of the polynomials used
solely to bound the derivative produces no physical jump.

Let \(B_i\) contain every origin incident to current cell \(i\) at
some time in the closed strip. The exact inverse is
\(v=1-(1-y)e^{-\tau}\). Taking outward endpoint bounds in both \(y,\tau\)
and transposing the incidence gives both directions of the cover.
For tube \(T\), nonnegative derivative bound \(J\) and forcing \(f\)
put \(r_b=\max_{i:b\in B_i}(JT+f)_i\), zero on empty origins. The test is
\[
 a_b+h_+r_b<T_i\qquad(b\in B_i).
\]
Up to first contact the derivative estimate holds. A characteristic
arriving at a proposed contact has the same origin for its entire past
in the strip. Integrating with damping discarded contradicts contact.
The finite closed cover includes shared faces. At the right face bound
the two components by
\[
 a_{Z,b}+h_+r_{Z,b},\qquad
 e^{-h_-}a_{M,b}+(1-e^{-h_+})r_{M,b}.
\]
The two clock extremes differ. The code retries a failed segment test
from the same already charged state and retains the maximum tube over
every substep of the terminal slab. This verifies the logic of
[compare](../../../plan/centre_cone/bondi_stage4_late_transport.py)
and [advance](../../../plan/centre_cone/bondi_stage4_shape_weight.py).
The [origin audit](../audit/signed/origins.md) checks the stencils
and actual integer face charges separately.

## Small returns with a variable error coefficient

Here \(q\) is the polygonal weight and \(K_0\ge1\) an error multiplier,
distinct from \(K=A_0L\). Take \(t>0\), \(K_0t\le b=6\,10^{-6}\).
Start with a \(q\)-weighted error at most \(.02K_0t^2\) relative to
\(w_*+tV+t^2Q_2\). The input to this step can be any smooth wave
meeting this inequality.

In the seven degree-four proposals replace orders zero and one by
the exact background and its variation in \(V\). The fixed-label
equation has a smooth solution map in continuous fields on the bounded
time interval by differentiating the integral equation. Thus the
constant and linear residuals and jumps vanish identically. The
[higher coefficients](../../../plan/centre_cone/bondi_stage4_shape_defects.md)
use the integrated radial equations above. The first dual comparison
controls the base plus \(2^{-14}\) times the trial variation in the sum
norm. The second permits an additional physical input error
\(10^{-13},.002\) before multiplication by \(2^{-14}\).
It can first be applied to \(W_1+\theta(V-W_1)\) as in
[the slope argument](entry.md#the-physical-slope-before-the-matched-return).
The dual slope propagation uses no eigenvector assumption on this test
input. After the slope bound it applies to \(V\) itself. Dividing the
first column by \(2^{-14}\) is needed for a pure variation bound.
For a joint base and \(t\)-variation discrepancy with \(t\le2^{-14}\)
the unscaled first column suffices.

Let \(F,A\) be the positive forced and homogeneous tables in
[shape transport](../../../plan/centre_cone/bondi_stage4_shape_transport.py).
In units \(K_0t^2\) the two comparisons add as \(F/K_0+.02 A\).
Indeed the matrices are common, the transpose and forward maxima
are subadditive, and each jump and forcing costs its unit bound divided
by \(K_0\). The corrected reference displacement and the error segment
fit because
\[
 .000047642+b^2(.000208+100)<10^{-4},\qquad K_0t^2\le b^2.
\]
This validates the use of the derivative domain centred on the exact
zero-amplitude solution in the reference comparison.

For the [moving section](../../../plan/centre_cone/bondi_stage4_shape_section.py)
write \(B\) for the exact base, \(\widehat E=B_E+t E_1\) for the
surrogate mean at a common time and \(e=\max(F+.02A)_Z\).
If \(\tau_*\) is the base crossing, the mean-value enclosure for the
true root is
\[
 \frac{\tau-\tau_*}{t}\in
 \frac{E_1/(B_E+[0,t]E_1)+[-K_0t,K_0t]e}
      {1-B_{E,\tau}/B_E}.
\]
Applying the same estimate at the two endpoints brackets the root.
The true radius clock is strictly increasing. In the code the interval
for the amplitude starts at zero and extends to \(b\). It therefore
covers \(t\) in the surrogate, \(K_0t\) in the clock quotient, and
\(K_0t^2\) in the squared field widths. These occurrences can be
bounded separately. There is no replacement of the actual linear
amplitude by \(K_0t\) in a cancellation.

At each label freeze \(f=(w_\tau+w_*'X_\tau)/s_\tau\) at the base
crossing and set
\[
 \mathcal H=w+w_*(X)+\mu t V(X)+\mu^2t^2Q_2(X)-f(s-T).
\]
The reflected base identity, the choice of \(f\), and the signed
eigenvector equation give \(\mathcal H=\mathcal H_\tau=\mathcal H_t=0\)
there at \(t=0\). In the last equality the spatial motion on the
section differentiates the identically zero base sum. Taylor expansion
on the surrogate at \(\tau_*+t\lambda\) now leaves only the
[quadratic remainder](../../../plan/centre_cone/bondi_stage4_shape_section.md#clock-and-exact-cancellation).
In units \(K_0t^2\) its absolute upper bound is divided by \(K_0\).
For the extra perturbation the differential, with \(P\) the outgoing
target and \(z=\delta\log L\), is
\[
 \frac{E}{L^2}\delta M-2wz+
 \frac{w+(1-X)P'+f}{E}\int_0^y Lz+
 \frac{w-XP'+f}{E}\int_y^1 Lz .
\]
Its absolute row uses \(F+.02A\) and the minimum weight over the
physical image. Since \(s=T\) at the true cut, the resulting weighted
error is at most \(142.24K_0t^2\). Dividing by \((\mu t)^2\) gives
\(<.014224K_0<.02(.8K_0)\). The transient can therefore be removed
on one real trajectory as in [entry](entry.md). No uniform numerical
onset follows.

## Finite launches and the reflected templates

In the next two sections \(u=t_{n-1}\) denotes the amplitude from
[entry](entry.md), independent of the local time coordinate above.
For the predecessor comparisons the nominal amplitude is
\(r=m^j u/\mu^k\), \(k=3,4\), with \(m\) the trial multiplier.
The rational direction now replaces the exact direction in the
surrogate. The [field checks](../../../plan/centre_cone/bondi_stage4_precise.py)
require the first dual column to be bounded by \(2^{-14}\) times the
second on all seven fields and slabs. Thus the replacement bounds
still apply. At the terminal slab \(r<2^{-14}\), so the unscaled
errors below \(.20\,10^{-28},10^{-28}\) and the density floor
\(.20\) pay the joint error \(10^{-28}\) in \(\log L,M\).
The polynomial clock has derivative greater than one and a margin
of \(10^{-7}\). Its defect and the true-to-polynomial discrepancy
are each below \(10^{-10}\). The Cauchy remainder only concerns
the explicit polynomial graph with its positive denominator tests.

Between the proposed and true crossing times the ratio of changes
in \(w+P(X)\) and \(s\) along the polynomial lies in the interval for
\(f=(w_\tau+P'X_\tau)/s_\tau\). Freeze that scalar and use the
preceding differential at the true time. If the times agree, the
time increment vanishes and any value in this interval suffices.
A unit log-density error
contributes the two integral masses \(X,1-X\), hence the absolute row
is at least \(2|w|+|w+f|\ge |f|\). This proves the substitution of the
unit terminal gain for the clock gain in [the cubic recurrence](entry.py).
The two depths enclose the same solution by uniqueness, so one may
use the smaller bound at the group endpoint.

The final return uses the same differential with the
[degree-eight clock graph](../../../plan/centre_cone/bondi_stage4_scaled_cut_section.py).
The initial discrepancy is split exactly as
\(p(-1)+2(u/U)(p(\theta)-p(-1))/(\theta+1)\),
\(\theta=2u/U-1\), \(U=24(.0000151)\). The quotient is a polynomial
at the endpoint. In the [separated propagation](../../../plan/centre_cone/bondi_stage4_scaled_cut_transport.py)
only the additive \(M\) rate and two additive jumps require the early
split after launch. All other defects stay in the constant channel.
Subadditivity gives \(C+(u/U)B+hA\) with \(h\le10^{-11}\).
The checked peak is below \(10^{-9}\) and the crossing interval
is inside the terminal slab.

There is a distinct **subgroup correction**. The section routine prints
its three costs before adding the discrepancy between one fit on all
of \([0,U]\) and three fits on thirds. On each third the difference
has degree at most eight. At its nine nodes evaluate the original fit
by rational cardinal polynomials, subtract the raw cut coefficients,
and bound the radial sup by their absolute sum. Multiplication by
\(41\cdot12\) covers the weight and the interpolation norm. The
checker proves the latter by bounding each cardinal product on
1024 closed intervals. The largest correction is below
\(2.1978\,10^{-22}\). Including it in both archived comparisons
leaves the same constant cap \(4.3507\,10^{-16}\).

## From the 47 groups to the restart

Write \(x=u/.0000151\) on a group \([l,h]\), \(\omega=(x-l)/(h-l)\).
Its prefix fit has global coordinate \((x-8g)/8\), \(g=\lfloor l/8\rfloor\).
The physical radius is now \(R_n\). The prefix reaches \(240/500\)
in label time. The [affine suffix](../../../plan/centre_cone/bondi_stage4_clock_transport.py)
uses speed \(\beta=(1-\omega)p+\omega q>0\), held fixed on each trajectory.
For a computational time \(\sigma\) the equations contain
\(\partial_\sigma-\beta(1-y)\partial_y\) and the entire right side
multiplied by \(\beta\). In [clock defects](../../../plan/centre_cone/bondi_stage4_clock_defects.py)
this creates degree-nine terms from both spatial transport and damping.
The nonlinear majorants are multiplied by the absolute speed polynomial.
Writing \(\mathcal I\) for degree-eight interpolation, any residual \(P\)
in the local parameter \(\xi\) obeys
\[
 \|P\|\le \|\mathcal I\|\max_i\|P(\xi_i)\|
 +\sum_{k\ge9}\|P_k\|\,\|\xi^k-\mathcal I(\xi^k)\|_\infty .
\]
The nonlinear products have at most eight factors before the speed,
so the maximum degree is \(65\). This estimate applies to the integrated
constraint rows, since radial integration commutes with interpolation.
The jumps have degree at most eight even across affine restrictions.
Only the two evolution rows are divided by the minimum speed after
interpolation. The label time substep is \(\beta/(500s_{\rm sub})\).

The prefix hands over **origins**, with elapsed time \(12/25\) in the
inverse foot. With a split into \(n=2\) patches, keep the original
fit until the prescribed switch. Then use patch \(i\) with
coordinate \(n\omega-i\), charging the jump against the old right face
restricted to these new nodes. Of 6423 archived rows, 416 coarse
tail rows are superseded, leaving 6007 active. Some discarded tails
would exceed the algebraic defect budget. Only the selected tables
can be used. The additional checker verifies the restriction matrices,
the selected algebraic radii and the affine node speeds, then verifies
each terminal leaf against the matching closed patch and error tile.
There are 66 polynomial patches and 240 error tiles. At group seams
the two chart times can differ. Either argument proves trapping for
the same physical member.

Here is the independent radius check. For each density node in
[the integer faces](packets.py) integrate its shifted Chebyshev series
exactly using zero moments at odd indices and \(1/(1-k^2)\) at even
indices. Restrict the nine-node interpolant of these means to a
terminal interval \([a,b]\) in patch coordinates. The Bernstein
coefficient of order \(i\) for the cardinal at \(j\) is
\[
 \frac{1}{\binom{8}{i}}[z^i]\prod_{k\ne j}
           \frac{8a-k+(8b-k)z}{j-k}.
\]
This follows by multiplying the eight affine factors. Positivity
and partition of unity bound the mean below by its least Bernstein
coefficient \(E_-\). With maximum log error \(\epsilon\) on the
tile and larger affine endpoint time \(\tau_+\), positivity gives
\[
 R_b/R_n\ \ge E_-(1-\epsilon)\sum_{j=0}^{17}(-\tau_+)^j/j! .
\]
The omitted Taylor remainder is positive. This check uses the actual
log-density enclosure and no saved lower radius or expansion sign.

## Fixed radius, regular core and annulus

The [fixed-radius comparison](../../../plan/centre_cone/bondi_stage4_phase_null.py)
needs the scalar gradient \(n=E N\) at common physical \(X\) on the
restart. Keeping \(X\) fixed, differentiation of
\(X^2n=E^{-1}\int_0^y R W\) gives
\[
 \dot n=(w-n)\dot E/E-w\dot K/K+
          E A_1(\dot K W+K\dot W)/K^2.
\]
Apply this first to the phase polynomial and then to the log-density
segment. In the second use \(\dot W=\dot M/L-W\dot Z\).
Interchange the nested integrals with \(I(y)=\int_0^y W\).
The coefficient of \(L(s)\dot Z(s)\) for \(s\le y\), after factoring
out \(E/R(y)^2\), is
\[
 \big[X^2(w-n)-Xw+I\big]\!(y)-\big[I+Xw\big]\!(s).
\]
The remaining terms are the integral of \(R\dot M/L\) with the same
factor and the suffix \((w-n)\int_y^1 L\dot Z/E\).
This verifies the ordered kernel including its full diagonal block.
The first radial cell uses the direct moment bound. The midpoint,
phase and perturbation bounds each use their own inverse-label hull.
The map is increasing at every intermediate state. No inverse of a
perturbed spatial derivative is taken.

In restart units set \(a=.1\), \(z=a-r(\cdot,a)\), \(H=a-z\).
Use \(y=r/H\) inside the core, \(U=(r\psi)_{rr}\), \(k=A_1U\),
\(G=g/\bar g(H)\), \(b=\bar g/\bar g(H)\) and \(D=2A_2(k^2G)\).
The initial \(U(0,y)=w(ay)\) has no additional factor \(a\).
The [regular core equations](../audit/annulus/core.md) give
\[
 y'=(y-b)/H,\qquad U'=Hy[D(2U-3k)+2Gk^3],\qquad
 p(z)=\psi_z(z,a)=\int_0^1 b k\,dy .
\]
The strict core tubes give continuation to \(Z=.057<a\). For the
second trace enclosure \(0\le b_y\le\alpha<1\) and \(b(1)=1\) imply
\((1-y)H/a\le1-y_0\le(1-y)(H/a)^{1-\alpha}\).
Integrating \(H(s)y(s)\) gives bounds \(yz(H+z/2)\) and
\(z(Hy+z/2)\). If \(g_+\) is the exponential bound from the tube,
convexity gives \(b\ge[1+(g_+-1)/3]^{-1}\).
Exchanging the two integrals for \(p\) gives the weight \(1-y\)
times a factor between this bound and one. Apply the factor before
summing when signs vary. Intersect the two trace bounds. The corner
value is \(q_c=\log(4g(a)/\bar g(a))\). These inputs come from the
same smooth member, ensuring compatibility along the inner boundary.

For the annulus relabel rays by \(r(0,v)=v\). Put
\(S=r^2,\ J=rr_v,\ V=r\psi_v,\ q=\log\Omega^2\).
The initial state is \((v^2,v,vn,q_c+2\int_a^v x n(x)^2\,dx)\).
For \(\mathcal H=-rr_z,\ \mathcal Z=r\psi_z,\ B=q_z\) the inner
values are \((H,Hp,-2Hp^2)\). The radial and time equations are
\[
 (\mathcal H,\mathcal Z,B)_v=
 (e^q/4,\mathcal H V/S,(e^q/2-2\mathcal H J/S-4\mathcal ZV)/S),
\quad (S,J,V,q)_z=(-2\mathcal H,-e^q/4,-J\mathcal Z/S,B).
\]
The [native sweep](../../../plan/centre_cone/bondi_stage4_fast_null.cpp)
accepts a proposed slope interval \(F\) only when its time tube
\(D=U_{\rm in}+[0,\Delta z]F\) has \(S>0, |q|\le8\) and the
recomputed slopes on \(D\) belong to \(F\). On each bin
the three partial integrals are enclosed in the displayed order.
Earlier bins cover the full time slab, the last endpoint adds zero
width and a retry advances no integral. Thus the product of tubes is
preserved by the time Picard map on continuous fields. On this bounded
set the vector field is uniformly Lipschitz. Picard differences decay
with the factorial denominator, so non-strict inclusion suffices.
The inner boundary data agree with the core by the time equations
and uniqueness. Differentiating those equations in \(v\) propagates
the matching derivatives. The [null constraints](../../../plan/centre_cone/bondi_stage4_horizon.md#horizon-regular-evolution-and-a-scalar-sign-test)
propagate since \(\partial_z(rC_v)=\partial_v(rC_z)=0\) for
\(C_i=r_{ii}-q_i r_i+2r\psi_i^2\). Neither mass nor its slope is
an evolved variable in this solver.

Finally \(\mathcal H>0\), \(J(0,1)=1\) and \(J_z=-e^q/4<0\).
The recomputed negative endpoint gives a unique earlier zero on
the outer ray and a strictly trapped sphere after it. At the zero
outgoing Raychaudhuri gives \(r_v\ge0\) all the way back to the core.
Consequently \(r_A\ge(a-Z)R_b>.00043R_n\). The increasing relabelling
at restart preserves the outer generator. The separate
[characteristic comparison](../../../plan/centre_cone/bondi_stage4_characteristic_hole.md)
then gives \(M_f\ge r_A/2\) under its spacetime hypotheses.

## Scope and reproduction

The [signed numerical inputs](../audit/signed/README.md) include
the polynomial ranges and residuals, dual and higher-order estimates,
derivative matrices, origin and jump inequalities and moving-section
enclosures. The argument assumes their validity with the indicated
arithmetic model. The checks here verify joins and a second scale
bound. They do not regenerate those products or repeat the null solver.
For that replay see [the instructions](replay.md). The optional
second command below reads the 25 local raw cuts and produced the
linked record. The first uses the pinned cost logs and saved partition.

~~~sh
.venv/bin/python -B output/verification/reduced/signed_transfer.py
.venv/bin/python -B output/verification/reduced/signed_transfer.py --check-cuts --write
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_signed_transfer.py
~~~
