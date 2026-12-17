# Transferring a finite-time cone test to an explicit order

Use the ordered negative-\(\Lambda\) problem and set
\[
 \gamma=\sqrt{3m-1},\quad K=8m^3(1-m)^2(1-2m),\quad
 1/3<m<1/2,\quad M=10^{220}\gamma^{-10},\quad N=n\gamma .
\]
Define a proper length bound and a sufficient order by
\[
 H=(2.1\cdot10^{13}+2100\log M)/\gamma,\qquad
 \boxed{n\ge \left\lceil 10^6 H/\gamma\right\rceil.}             \tag{1}
\]
This gives a numerical threshold for **using a successful test**.
Its domain in the initial data matters. In particular the
[limiting localization](slope_contact.md#7-inside-the-polynomial-band)
cannot simply be assumed for a finite profile.

## 1. Cases in which the test applies

At a non-affine profile put the smaller inward slope first.
Normalize that end to unit slope. Consider either of the following.

* **Fixed level.** Suppose the matching equations fail to give
  regular local coordinates including \(K\). By the
  [incoming cut theorem](../../../CUT_TRANSVERSALITY.md)
  and [finite vertex theorem](../../../FINITE_VERTICES.md), the
  incoming cut specified below exists and the differentiated
  finite matching residual vanishes on all axis variations at
  fixed \(K\).
* **Detached component.** Suppose the profile lies on such a
  component. The [finite selection argument](effective_zero.md#1-which-axis-is-selected)
  gives the same cut and lower mode bound. The
  [attachment interval](../../../STRIP_ATTACHMENT.md) rules out a
  slope tie. At an interior maximum of \(g|S|\) with this choice of
  end, the derivative of the finite residual vanishes in direction
  \(X=\partial_P+2(1-g)\partial_D\), where \(K=2gPD\) and
  \(S=2(1-g)(P-g)-D\). Otherwise the implicit function theorem
  would allow increasing \(|S|\) at fixed \(g\) on that component.
  This uses a regular outgoing graph and a fixed angular lift as
  in [the derivative calculation](effective_interior.md). The same
  proof applies to a local extremum.

In both cases \(N\ge10^{18}+10^7\log M\). Take proper distance
\(s\) from this axis. Let \(a\) be the left edge of the passage
in the incoming cut theorem and
\[
 s_c=a+(2\cdot10^{13}+2000\log M)/\gamma .
\]
There is a terminal match from this cut with reference \(R_c=2\),
scaled length \(T>N/3\), and
\[
 |Y_i|,\ \|\xi\|,\ |P_c|\le10^{-25},\qquad
 \|\xi\|>e^{-10^{16}}M^{-100000}.                               \tag{2}
\]
Here \(P_c\) is scaled log-volume velocity and \(P\) is a raw jet.
The [pressure and radial bounds](effective_zero.md#2-finite-state-guards)
and the [finite raw jet bounds](effective_zero.md#5-finite-upper-bounds-for-both-jets-and-the-initial-volume)
apply through \(s_c\). In the fixed-level case these calculations
use exactly the same guards by
[positive pressure through the cut](../../../FINITE_VERTICES.md#1-positive-pressure-through-the-cut).

For two jets above \(2^{-41}\) the left edge is \(a=5\).
Otherwise, in the detached case use the
[bounded exit variation](effective_zero.md#3-arbitrarily-long-vertex-passages)
at \(s_e\) and start at that exit. Indeed \(a\le\max(s_e,5)\).
Thus \(s_c-s_0\le H\) whenever \(s_0\) is the regular start in
§2 or that exit. This removes the time spent near the small-jet
vertex even at arbitrarily small \(K\).

## 2. A stable trajectory with a corrected tangent

Use physical time \(\sqrt2 s\), and physical state
\[
 A=(G,L,J,R_f,p_f,a_f),\quad L=P_{\rm warp}/G,\quad J=K/(G^3L^2).
\]
The last three coordinates are derivatives of
\((\log\sqrt Q,\log(G^3L),\log G)\) in that time.
Use the maximum norm. Let \(s_0\ge .1\) be a start as above with
\(s_0\le s_c\). For a physical variation assume
\[
             \|\delta A(s_0)\|,\ |\delta K|\le e^{20000H}.
\]
For the vertex exit the same proof only needs \(|R_f|\le10\)
there. Assume the variation annihilates the reduced finite residual.
A variation evaluated at a moving cut can differ from a fixed-time
one by a flow tangent. This does not alter the hypothesis since
moving the cut along the same matched solution keeps the eliminated
terminal equations satisfied, with the corresponding change of
length. See [the finite cut argument](../../../FINITE_VERTICES.md#2-finite-use-of-the-ordinary-positive-end-cones).

**Comparison lemma.** There is an exact trajectory approaching \(E_+\)
with the same \(K\), and a variation tangent to its stable surface
with the same \(\delta K\), whose physical states and variations
differ from the finite ones by at most \(e^{-N/40}\) throughout
\([s_0,s_c]\). For several variations on the same trajectory one
may use one common corrected state. If only their average annihilates
the residual, the corrected average is tangent.

**Proof.** The [polynomial field](../../../VERTEX_FLOW.md#2-entry-in-six-physical-variables)
has derivatives of norms below \(10^4\) and 100 through second
order on a unit neighborhood of the finite segment. Indeed
\(-1<R_f\le10\) by comparison with \(\coth(\sqrt2 s)\)
and the finite lower barrier. Complete the square in
\[
  6G+L+J-4+2Z=4R_fp_f,\qquad
  Z=p_f^2-3p_f a_f+3a_f^2\ge\max(p_f^2/4,3a_f^2/4).
\]
It gives \(p_f<81,\ |a_f|<50,\ L+J<805\).
In fact \(L+J\le 40p_f+4-p_f^2/2\le804\). We also have
\(R_f>-.75\), as required for the stronger radial guard in the
raw solver. When \(R_f<0\), the constraint and \(p_f>0\) give
\(G<2/3\), hence \(R_f'<1/2-R_f^2\). A value at or below
\(-.75\) cannot return to positive \(R_f\) at the cut.
Since \(\sqrt2<3/2\), the derivative growth on this interval
is bounded by \(e^{15000H}\) in either direction.
The incoming physical variations are therefore bounded by
\(e^{35000H}\) everywhere.

At \(s_c\) pass to the Cartesian transfer chart
\((K,R,P_c,\xi)\) of [the two chart estimates](effective_interior.md#5-derivatives-in-both-cut-charts).
In either direction the first and second derivatives are bounded
by \(M^{40}\) on the specified half balls. In particular the
variation norm at the cut is below \(e^{36000H}\).
Put \(z=\|\xi\|\) and use a local angular lift \(\theta\).
By (2) and \(10^{16}+100000\log M<600H\),
\[
 |\delta Y_i|+|\delta z|+|\delta\theta|+|\delta K|<e^{37000H}.
\]
Write the finite residual as \(P_c-P_s+D_T\), with the length
and outgoing variables eliminated. By
[the correction estimate](effective_interior.md#1-result-and-explicit-threshold-at-a-cut),
\[
 |D_T|<e^{-N/3},\qquad
 |\delta D_T|<e^{-N/6+37000H}\le e^{-N/8}.                        \tag{3}
\]
For fixed \(K\) the same estimate follows directly from
[terminal elimination](../../../CUT_TRANSVERSALITY.md#4-the-derivative-at-finite-length).
Here \(T>1000\log M\).

Replace **only** \(P_c\) by \(P_c+D_T=P_s\) at that cut and
\(\delta P_c\) by \(\delta P_c+\delta D_T\).
This is the exact stable graph, and the corrected derivative of its
defining function equals the original finite derivative. This is
also true on taking an average by linearity. There is no division
by the stable derivative in the direction being tested. The
state change is smaller than \(M^{-12}/2\), within the domain
of the inverse chart. By (3) the
physical state changes by at most \(M^{40}e^{-N/3}\), and the
physical variation changes by at most
\[
       M^{40}(e^{-N/8}+e^{36000H-N/3})<e^{-.12N}.
\]
The second term allows for variation of the inverse differential.

Evolve this exact stable trajectory backwards to \(s_0\). The
state difference is below \(e^{-.30N}\) by the first derivative
bound, closing the continuation in the unit neighborhood.
For the variation difference, variation of constants gives
\[
 e^{15000H}\left(e^{-.12N}+150H e^{35000H-.30N}\right)
                  < e^{-N/40}.
\]
The positive physical factors stay positive by their multiplicative
equations. The correction at \(s_c\) preserves the energy shell,
as do the flow and its differentiated equations. The nonzero mode
in (2) excludes the homogeneous solution. This proves the lemma.

## 3. Applying the lemma to interval calculations

The regular starts used here are the volume cuts \(x=1/8,3/8,1/2\).
The bounds \(x(1-x)\le Q\le x(1+2x)\) place these cuts at
\(.1<s<2\). For the fixed-\(K\) calculation with \(K\ge.04375\)
and the jet bounds \(P<11/4,\ D<4\), both \(g\) and \(P\)
exceed \(1/1024\). The raw variations at fixed \(K\) holding
either \(P\) or \(g\) constant cost less than \(10^4\) in raw
jets for unit speed in the other variable. The four angular
variations and \(X\) have raw components below 5. The
[regular-axis estimates](../../../FINITE_VERTICES.md#5-a-bounded-test-in-ordinary-jet-coordinates)
give a bound \(e^{400}\) per unit raw variation at \(x=1/32\).
These local estimates only require the jet and axis bounds
through that station. The larger order assumption there concerns
subsequent propagation.
To continue to a fixed larger \(x\), adjoin \(x,\log q\) to the
physical system with derivatives \(q/\sqrt2,R_f\), where \(q=\sqrt Q\).
At \(1/32\) the log variation of \(q\) is bounded by the same
estimate on \(\delta Q/Q\). Throughout this short segment
\(1/8<q\le1\). The time interval is below 3 in physical time,
the enlarged derivative norm below \(2\cdot10^4\), and recovering
a fixed-\(x\) variation costs at most \(10^7\) by division by
\(q/\sqrt2\) and the field bound. This more than suffices for
the starting budget. In the vertex case use the normalized exit
variation directly.

Only the true finite profile is used for the initial cuts, scalar
exclusions and state guards outside the cone tests. The corrected
trajectory need not be regular at an earlier axis. At an interior
station on it the energy constraint holds, its log volume increases
to the limiting volume by monotonicity of \(p_f/\sqrt Q\), and
the [radial inequality](../../../MID_RADIAL.md#4-a-global-bound-in-canonical-coordinates)
holds by comparison with the positive future. The incoming and
positive-end cone proofs use exactly such a future trajectory,
with no further past requirement. In particular the positive
orientation argument is local to the late stable graph.

The raw solver coordinates are \(R_f,G,a_f,L,Lp_f,La_f\). Products
and their variations cost less than \(e^{40000H}\) in comparing
the two trajectories, using the first two bounds in the proof.
For clarity use the sharper estimate immediately before the final
weakening in §2. That expression is below \(e^{-.10N}\), so
even this product cost gives error below \(e^{-N/40}\).
The vertex coordinates \(R_f,p_f,L,p_f-3a_f,J\) cost less.
Thus \(2^{-600}\) is ample. The [replay](effective_shadow.py)
adds \(2^{-500}\) in the state and derivative radii and
\((1+|\beta|)2^{-500}\) in the shared pressure conditioning
formula, where \(\beta\) is its projection coefficient.
This last addition pays for independent errors in both the target
and conditioning coordinates. Only the cone tests require
enclosure of the corrected data. The vertex solver separately
uses \(2^{-600}\). All times in the raw solver follow the start
by less than 200 proper units, well before \(s_c\).

Consequently a positive test on **one** fixed-level axis
variation contradicts criticality. A positive test on the
normalized vertex variation contradicts a zero of \(X\).
Positive tests for **all four** angular variations contradict a
zero of their average \(X\). Indeed their normals can be evaluated
at the same late stable trajectory and are then positive linear
evaluations on the corresponding corrected vectors. Different
successful cone times are harmless. Only the average is required
to be tangent in this last argument.

The [coverage statement](effective_band.md) identifies the data
on which these tests have actually been completed. The differential
argument and validated interval integration remain outside Lean.
