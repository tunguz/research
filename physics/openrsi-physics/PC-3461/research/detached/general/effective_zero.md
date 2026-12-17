# Selection and a bounded tangent after a finite vertex passage

Consider a non-affine profile on a detached component at \(K>0\).
Order the axes with the smaller slope first, normalize each inward
slope to one separately, and put
\[
  g=G(0),\quad P=G_x(0)+2g(1-g),\quad
  S=-G_{xx}(0)=2(1-g)(P-g)-D,\quad K=2gPD .
\]
Use \(X=\partial_P+2(1-g)\partial_D\) at the first axis.
Write \(\chi=3m-1=\gamma^2,\ M=10^{220}\gamma^{-10}\) with
\(m\in(1/3,1/2)\) the upper homogeneous root. Assume
\[
                   N=n\gamma\ \ge\ 10^{18}+10^7\log M .           \tag{1}
\]

**Results.** The first axis is strictly selected by \(g|S|\).
The pressure and radial guards in §2 hold up to the incoming cut
even if the profile is regular for projection to \(K\).
If two first-axis jets are at most \(2^{-41}\), there is a cut after
the possible long vertex passage where the normalized \(X\) variation
and all six physical coordinates have absolute values below 10.
From that exit to the incoming cut the proper length is less than
\(4\cdot10^{13}\), independently of \(K\). Within the next 22.5
units of physical time after exit the forward tangent reaches
an ordinary positive-end cone, with an explicit tolerance for
comparison to a nearby stable solution.

This yields a quantitative test against a finite tangent at a
detached maximum, using the [comparison bound](effective_shadow.md)
for passage to the stable solution and its tangent. In particular
the ordinary cone alone is a test on a limiting trajectory.

## 1. Which axis is selected

Use [strip attachment](../../../STRIP_ATTACHMENT.md) and
[the incoming-axis theorem](../../../EFFECTIVE_INCOMING.md).
They exclude the two-long-side case on a detached component.
For precision, if the shorter length in the scaled core were at least
\(1000\log M+300\), keep the two lifts and continue to equal lengths
as in [the two-sided attachment proof](../../../EFFECTIVE_INCOMING.md#4-the-double-end-forces-a-long-side-on-the-left).
That argument from the long crossing onwards only uses the length
and transfer bounds. In every other case the longer segment points
towards the larger slope, with
\(\log(a_R/a_L)>1.44N\), by [the slope comparison](../../../EFFECTIVE_STRIP.md#1-balanced-slopes-force-two-long-sides)
with the extra 300 units absorbed by (1).

Write \(a\) for the left endpoint of
\(I=\{\operatorname{dist}(s,\partial)\ge5,\ U\ge-100\}\), where
\(s\) is proper distance and \(U=\log(G^2 P_{\rm w})\) with
\(P_{\rm w}\) the pressure field. The [incoming cut](../../../CUT_TRANSVERSALITY.md#1-location-of-the-cut)
\[
                 s_c=a+(2\cdot10^{13}+2000\log M)/\gamma
\]
lies in the positive part of the scaled core. The additional
299 units in the allowed short side do not affect this conclusion.
The remaining scaled length to the normalized outgoing section is
\(T>N/3\). The bounds in §§1–3 of that proof apply verbatim.
They require the long segment and the incoming jet dichotomy, both
available here by detachment. The vanishing of a differential at
fixed \(K\) enters only in §4 of that proof.

At the larger axis use [the terminal graph](../../../EFFECTIVE_ENDS.md#3-transverse-terminal-graph)
and its [actual entry theorem](../../../EFFECTIVE_ENDS.md#4-why-actual-long-profiles-reach-this-graph).
In those coordinates
\[
 g_R=1-2m+\chi b,\qquad
 P_R=\chi^2(1+d)+2g_R(1-g_R),\qquad S_R=-\chi^3\lambda_R .
\]
Here \(|d|,|\lambda_R|\le M^{-110}\) and \(|b|\le10^5M^{-4}\).
At the reference point \(P_R=(1-m)^2\ge1/4\),
\(P_R-g_R=m^2\ge1/9\). The displayed bounds give
\(P_R>1/5,\ P_R-g_R>1/10,\ g_R<.4,\ D_R>1/10\).
At the normalized outgoing cut the terminal radius is
\(\lambda_R |v|\), with \(|v|>M^{-4}/2\).
By [the terminal transfer (9)–(10)](../../../EFFECTIVE_ENDS.md#5-solving-the-terminal-equations)
its absolute value is at most \(40 e^{-T/2}\), using incoming
radius at most one. Consequently
\[
              g_R|S_R| < 25K\cdot80M^4 e^{-N/6}.
\]
The factor \(K\) is essential here.

At the smaller axis the [finite jet bound](../../../TAIL_FACES.md#1-the-finite-domain)
gives \(P_L<6,\ D_L\le48\). If
\(|G_{xx}(0)|/\chi^3>M^{-60000}\), then
\(g_L|S_L|>K M^{-60001}/576\), since \(\chi^3>M^{-1}\).
In the other case [the small-jet alternative](../../../EFFECTIVE_INCOMING.md)
gives \(g_L>.9\) and \(K\le10^6 S_L^2\) with
\(0<|S_L|\le M^{-60000}\). Thus \(g_L|S_L|>.9K/(10^6|S_L|)\),
also exceeding \(KM^{-60001}/576\). Inequality (1) gives strict
selection uniformly, including arbitrarily small \(K\).
Because \(S=3W/10\) in inward unit jets, this is the selection
of [the one-derivative test](equal_switch.md#1-a-single-derivative-sufficient-for-connectivity).

## 2. Finite state guards

The proof of [positive pressure](../../../FINITE_VERTICES.md#1-positive-pressure-through-the-cut)
uses only the lower mode bound
\(\|\xi(s_c)\|>e^{-10^{16}}M^{-100000}\) from
[CUT_TRANSVERSALITY §§1–3](../../../CUT_TRANSVERSALITY.md)
and the remaining long segment. Both hold by §1. In particular
\(U_x>0\) through the cut. With time \(t=\sqrt2 s\), put
\(q=\sqrt Q,\ R=(\log q)',\ p=U',\ A=(\log G)',\
L=P_{\rm w}/G,\ J=K/(G^3L^2),\ H=p-3A\), with primes in \(t\).
Then
\[
 0<G<1,\quad L,J,p>0,\quad R>-1,\quad
 R+A/2>-\sqrt{G/2},\quad G^3L\le 2m^3(1-m)\le1/8 .
\]
The two radial inequalities follow by the same barriers since
at \(s_c\) both radial expressions are positive. Also
\(LJ\ge (2-2m)(2-4m)\). The upper pressure test by convexity at
fixed \(L\) in [the volume proof](../../../VOLUME_CUT.md#1-using-the-volume-equation-at-a-cut)
is pointwise and still applies under its original guards.

There is an exact finite version of [the canonical radial bound](../../../MID_RADIAL.md#4-a-global-bound-in-canonical-coordinates).
Use the notation of that proof, distinct from physical time above.
It gives \(\rho=R_{\rm can}\exp(\alpha M_{\rm can})\),
\(\rho_\theta=1-\rho^2-\mathcal E,\ \mathcal E\ge0\) using only
the energy equation and the supporting inequality. At the incoming
cut \(R_{\rm can}>0\) since \(2q_s/(\gamma q)\) differs from 2
by less than \(10^{-25}\), and both \(|U_s|,|(\log G)_s|\)
are below \(10^{-34}\gamma\) by the scaled core. Thus
\[
 1+\rho(\theta)=e^{-2(\theta_c-\theta)}(1+\rho(\theta_c))+
 \int_{\theta}^{\theta_c} e^{-2(t-\theta)}
          ((1+\rho(t))^2+\mathcal E(t))\,dt>0 .
\]
This proves \(R_{\rm can}>-\exp(-\alpha M_{\rm can})\) up to the
cut, including the guard \(R_{\rm can}(1+2M_{\rm can}/15)>-1\)
of [the angle calculation](scale_upper.md#3-earlier-decisions-at-high-warp).

## 3. Arbitrarily long vertex passages

If at least two jets exceed \(2^{-41}\), the
[finite initial volume argument](../../../FINITE_VERTICES.md#4-lower-volume-at-a-fixed-distance-from-the-smaller-axis)
already gives \(a=5\). Suppose instead that two are at most
\(2^{-41}\). The sum of these two is at most \(2^{-40}\).
Apply the scalar exclusions in [the finite vertex computation](../../../FINITE_VERTICES.md#3-excluding-all-three-vertices)
to locate the large jet, and the two-copy
[entrance computation](halfline_vertex.md#1-two-representations-of-the-same-orbit)
for the \(X\) tangent. The entrance and scalar exclusions only
use the guards in §2. All finite times involved are before \(s_c\).
This places the trajectory and tangent in the
[vertex block and invariant cone](halfline_vertex.md#2-a-bounded-tangent-through-the-long-passage).
They persist for arbitrary duration until the first exit.
It precedes the left edge of the scaled core, since the block
has \(G>.93\) and the core has \(G<.51\). The core starts more
than 100 proper units before \(s_c\), leaving time for all exit tests.

The face \(u=-1/16\) is excluded by the state-only row
`finite -1` of [the earlier finite computation](../../../finite_vertices_replay.txt).
The other possible exit has \(L=1/256\) and
\(J\le2^{-29}\) by the small input bound on \(K\).
Our [checker](effective_zero.py) covers the 16 equal panels of
\(-1/16\le u\le1/16\) with \(|v|,|w|\le1/512\) and
\(0\le J\le2^{-29}\). On every panel except index 2 it permits
only the finite state exclusions in §2. Hence
\(-6/128\le u\le-5/128\) at exit.

Write \(s_e\) for this exit. Then \(U(s_e)>\log(.93^3/256)>-6\).
By monotonicity \(a\le\max(s_e,5)\). Since
\(m>1/2-2^{-35}\), we have \(\gamma>.69,\ \log M<800\).
Therefore
\[
             100<s_c-s_e\le 5+
   (2\cdot10^{13}+2000\log M)/\gamma <4\cdot10^{13}.
\]
The duration between initial axis and exit has disappeared from
the estimate.

At the exit let \(\ell=\delta L\) for the incoming variation \(X\).
It is positive. Use the [exit normalization](halfline_vertex.md#3-orientation-on-the-exit)
\[
 \widetilde\delta=(L/\ell)\delta-H^{-1}d/dt,\qquad
 \delta_*=\widetilde\delta/(\widetilde\delta u).
\]
The denominator is above .020. This is a positive multiple of
the given variation plus a flow vector, so any vanishing matching
derivative remains zero. In particular a moving cut is allowed
when the terminal length has been eliminated. The normalized tangent
has \(\delta_* u=1,\ \delta_* L=0\) and
\[
 |\delta_* v|\le1/2,\quad|\delta_* w|\le3/2,\quad
 |\delta_* J|\le1/64,\qquad 0<\delta_* K\le2^{-16}.
\]
By the block matrix \(|\delta_* R|<1,\ |\delta_* p|<4,\
|\delta_* H|<3\). Thus \(|\delta_* A|<3\), and the identity
\(6G=4-L-J+4Rp-2(p^2+pH+H^2)/3\) gives
\(|\delta_* G|<10\). The six coordinates \((R,G,A,L,p,J)\)
and their variations are all bounded by 10.

## 4. A test with error allowances

On panel 2 we use the [ordinary varying-angular tests](halfline_interval.md#2-positive-end-test-and-orientation)
with the same eight tangent subdivisions as the original vertex
exit calculation. At any successful test time the state and variation
can each be perturbed by \(2^{-600}\) in each of
\((R,p,L,H,J)\), keeping the same \(K,\delta_*K\), provided
the perturbed orbit obeys the stable state constraints at that cut.
The perturbations need not be made at the start of the step.
In particular errors below \(e^{-1000}\) in each of
\((R,G,A,L,p,J)\) and their derivatives suffice, since the change
in \(H=p-3A\) costs at most a factor four.

To verify this, the driver removes the two earlier radial and
remaining-deficit tests in the state clipping routine. It tests
the unperturbed finite state there using §2. Only for the cone
test it widens every state and variation interval before pressure
conditioning. Each conditional estimate of a component \(y\)
from \(p\) uses a real slope \(b\) and a shared enclosure of
\(y-bp\). Its added error is \((1+|b|)2^{-600}\) by the triangle
inequality, also included by the code. Any empty intersection
then contradicts the existence of the specified stable comparison.
Neither the perturbed state nor its tangent is fed back into the
unperturbed Taylor calculation. This is valid for comparison with
a single nearby stable orbit and variation that satisfy the error
bounds at all trial cuts. If such a comparison exists, a state-only
exclusion or an empty intersection is impossible and at least one
positive cone must succeed. This contradicts tangency of the
comparison variation to the stable manifold. The finite comparison
estimate itself is a separate hypothesis.

The solver inherits the arithmetic and enclosure assumptions of
[the vertex calculation](halfline_vertex.md#4-verification).
The computation covers at most \(180/8\) physical time units
after exit. The final run used 128 roots, 95,728 nodes, 24,425
exclusions and 23,503 cone leaves, with 8,847,172 trial steps
and maximum depth 17. All cone leaves are on panel 2.
Replay the input and additional tests from the PC-3461 directory.

~~~sh
python3 -B finite_vertices.py --replay --jobs 4
python3 -B research/detached/general/halfline_vertex_check.py
python3 -B research/detached/general/halfline_vertex.py --part entry --jobs 4
python3 -B research/detached/general/effective_zero.py --jobs 4
~~~

This calculation is outside Lean.

## 5. Finite upper bounds for both jets and the initial volume

Under (1), every profile in the statement satisfies
\[
                  P<11/4,\qquad D<4,\qquad
           g^2P>2K^2\,2m^3(1-m).
\]
If two jets exceed \(\delta=2^{-41}\), then \(a=5\). No regularity
assumption on the fixed-\(K\) matching equation enters these conclusions.

For the upper bounds replay only the [upper pressure cover](../../../TRIJET.md#1-a-scalar-cover)
and the [scalar jets grid](../../../VOLUME_CUT.md#3-small-volume-on-the-negative-side).
Both start from the finite bound \(g/2+3P/16+D/48\le1\).
The first excludes
\((P,D,g)\in[11/4,6]\times[0,64]\times[0,1]\).
The second uses \([0,8]\times[0,64]\times[0,1]\) and retains only
boxes on which \(D<4,\ 4(2m^3(1-m))PD^2<1/2\). This last inequality
is the stated lower bound on initial volume by \(K=2gPD\).
The only initial tests beyond the finite jet bound are
\(K\le.043896,\ g^2P\le1/8\). Angular bisection supplies the same
upper volume bound as in §2. At interior cuts the only state
exclusions are violations of \(Q>0,\ 0<G<1,\ G^2P_{\rm w}\le
2m^3(1-m),\ (G^2P_{\rm w})_x>0\). All hold by §2 up to \(s_c\).

Here it is necessary to bound the actual time of the tests. The
[scalar flow](../../../FLOOR.md#2-a-polynomial-flow-from-the-first-cut)
has time \(\theta\) satisfying \(dx/d\theta=Q\), so \(ds/d\theta=\sqrt Q\).
Every axis cut has \(x\le1/4\), hence \(s\le\pi/3<2\)
by \(Q\ge x(1-x)\). In each accepted step the new checker requires
the sum of absolute retained Taylor bounds for \(Q\) and its
absolute tail bound to be **each** below \(2^{40}\).
These are the entries `all.a[0]` and `e.a[0]` after the absolute
tail test. Thus \(Q<2^{41}\) throughout the step. Failure of this
additional test triggers subdivision. The maximum elapsed distance
through 48 steps is bounded by
\[
          2+48(3/8)2^{21}<4\cdot10^7<s_c .
\]
This includes trials where a scalar chart might otherwise reach
an arbitrarily large volume displacement. All covered jets of an
actual profile necessarily reach the tested cuts. Indeed up to
the first possible loss of the chart, the above distance bound
keeps the solution strictly inside the two finite axes and hence
\(Q>0\) by regularity. The proof uses the same Taylor enclosures
and arithmetic assumptions as the cited covers.

For the last assertion take \(x_0=1/32,\ b=GP_{\rm w}\). The
[normalized axis-series estimate](../../../FINITE_VERTICES.md#4-lower-volume-at-a-fixed-distance-from-the-smaller-axis)
uses just \(G<1\) through this cut and the jet bounds. It gives
\[
 \begin{aligned}
 G(x_0)&>.49(g+x_0P+x_0^2D),\\
 b(x_0)&>.49(gP+x_0gD+x_0^2PD).
 \end{aligned}
\]
With two jets above \(\delta\), the first bracket exceeds
\(x_0\delta\), the second \(x_0^2\delta^2\). Consequently
\(e^{U(x_0)}=G(x_0)b(x_0)>.49^2x_0^3\delta^3>e^{-100}\).
The cut is at proper distance below one. Pressure stays positive
through \(s_c\), so \(U(5)>-100\) and \(a=5\).

Replay with
`python3 -B research/detached/general/effective_zero.py --jets --jobs 4`.
The two scalar runs passed with the following counts.

| Cover | Root boxes | Nodes | Series attempts | Trial steps | Retained |
|---|---:|---:|---:|---:|---:|
| \(P<11/4\) | 16 | 33,530 | 29,003 | 363,999 | 0 |
| \(D<4\) and initial volume | 16 | 308,936 | 272,497 | 2,919,325 | 5,140 |
