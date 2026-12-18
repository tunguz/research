# A terminating search for an all-angle order cutoff

Use ordered axes and the completed order spaces of the
[upper-band theorem](effective_band.md). Put
\[
 j_0=10^{5\cdot10^{15}},\quad K_b=7/160,\quad
 m=(1+\gamma^2)/3,\quad k(m)=8m^3(1-m)^2(1-2m),\quad
 A=2m^3(1-m).
\]

**Result.** The unrestricted [interval search](effective_enclosures.py)
terminates in the arbitrary-precision model of the
[enclosure proof](effective_enclosures.md). If \(q_*\) is the largest
padding exponent on the accepted leaves, then
\[
                 n\ \ge\ \max\{j_0,512q_*\}                     \tag{1}
\]
suffices for the completed disk and the angular fiber diagram of
[effective_band §3](effective_band.md#3-counting-by-continuation)
throughout \(0<K<32/729\). In particular both non-affine signs are
connected and both closures meet Kerr. This gives a terminating
algorithm. **The full search has not been evaluated.** No estimate of
its practical runtime or numerical value of \(q_*\) is asserted.
The proof uses earlier computer-assisted theorems and is outside Lean.
The [localized version](accelerate_band.md#4-a-single-chart-for-the-remaining-search)
uses one positive-jet chart after separate interval exclusions at both
ends of the range.

## 1. Compact input charts

For \(0<K\le K_b,\ n\ge j_0\), suppose regularity of the projection
to \(K\) fails at a non-affine profile. Use the end of smaller
inward slope, normalized to \(Q_x(0)=1\) in volume \(x\), and set
\[
 g=G(0),\quad P=G_x(0)+2g(1-g),\quad
 D=G_{xx}(0)+2(1-g)(P-g),\quad S=-G_{xx}(0).
\]
Use the fixed-level case of
[the comparison argument](effective_band.md#1-a-bound-for-transferring-cone-tests).
Since \(k\) decreases on \(1/3<m<1/2\), we have
\(\gamma>81/1024\) and \(\log\mathcal M<600\), with
\(\mathcal M=10^{220}\gamma^{-10}\). In particular its order hypothesis
holds. By the [finite vertex result](../../../FINITE_VERTICES.md)
and the [finite jet bounds](effective_zero.md#5-finite-upper-bounds-for-both-jets-and-the-initial-volume),
the following closed conditions cover every such failure.
\[
\begin{gathered}
 81/1024\le\gamma\le3/4,\quad 2\gamma^2\le1,\quad
 0\le K=k(m)=2gPD\le K_b,\\
 0\le g\le1,\quad 0\le P\le11/4,\quad 0\le D\le4,\quad
 g^2P\le A,\qquad P^2((4-6g)g-P)\le K,\\
 |2(1-g)(P-g)-D|=|S|\ge2^{-60000000},\qquad
 \text{at least two jets are at least }\delta=2^{-41}.
                                                               \tag{2}
\end{gathered}
\]
Indeed the last inequality on the second line is \(U_x(0)\ge0\)
multiplied by \(gP^2\), using \(U=\log(G^3 L)\),
\(L=P_{\rm w}/G\) with \(P_{\rm w}\) the metric function, and
\(U_x(0)=6g+P/g+K/(gP^2)-4\) from the energy.
The [incoming dichotomy](../../../EFFECTIVE_INCOMING.md)
after the vertex exclusion gives
\[
 |S|=\gamma^6|\lambda|>\gamma^6\mathcal M^{-60000}
     >2^{-24}e^{-36000000}>2^{-60000000}.
\]
This small but positive floor is used to exclude a limiting affine cap.

Write the jet triple as \(b=(g,P,D)\) temporarily. For each choice
of the two largest jets \(b_i,b_j\), take independent coordinates
\((b_i,b_j,\gamma)\) in the bounds (2) and put
\(b_\ell=K/(2b_i b_j)\) for the third. Require \(b_\ell\le b_i,b_j\).
The three closed charts are compact, including ties and \(K=0\).
Their two logarithmic coordinate derivatives at fixed \(K\) are
\[
          v_h=b_h\partial_{b_h}-b_\ell\partial_{b_\ell},
          \qquad h=i,j .                                       \tag{3}
\]
They span the tangent plane of the product constraint, even when
\(b_\ell=0\). The inequalities in (2) restrict the search points
only. Derivatives use the whole chart extension across those bounds.

## 2. A common regular cut

Here we need positive data and ordinary smooth dependence at
\(x_0=1/64\) for **every** point in (2), including points that
do not represent profiles. We adapt
[the axis bounds](../../../FINITE_VERTICES.md#4-lower-volume-at-a-fixed-distance-from-the-smaller-axis)
to the earlier cut. Write \(b=GP_{\rm w}\) from now on,
\(Y=G_{xx},\ W=G_{xxx}/G\), with the regular continuation at zero
given by the [axis series](effective_germ.md). Use
\[
 Q_{xx}=6G-2,\quad Y_x=GW,\quad
 W=-10Q^{-3}\int_0^x Q^2Y,\quad b_{xxx}=-Wb.
\]
As long as \(|G|\le2,\ |Y|\le20\), one has
\(57/64\le Q/x\le71/64\) by integration, hence
\(\|W\|_\infty\le7\|Y\|_\infty\le140\).
Since \(|Y(0)|\le 4+2(11/4)\) and \(|G_x(0)|\le 11/4\),
integration strictly improves both bootstrap bounds through \(x_0\).
This also gives continuation to the cut since the equations are
regular at positive \(Q\) in these variables.

For any \(0<y\le x_0\), divide the two axis quadratics
[displayed in §4](../../../FINITE_VERTICES.md#4-lower-volume-at-a-fixed-distance-from-the-smaller-axis)
by \(g+yP+y^2D\) and \(gP+ygD+y^2PD\), respectively.
Both divisors are positive. Each normalized quadratic has supremum
norm below \(5/2\) on \([0,y]\) and value at least \(1/2\) at \(y\),
by bounding the coefficients of the three nonnegative weights
in its divisor. The integral remainder has operator norm at most
\(140y^3/6\) on either normalized function, so the suprema stay below
3 and the endpoint values exceed .49. Thus \(G,b>0\) at all positive
\(x\le x_0\), and
\[
       G(x_0)b(x_0)>.49^2 x_0^3\delta^3>e^{-100},\qquad
       .1<s_0=\int_0^{x_0}Q^{-1/2}\,dx<1 .
\]
The first divisor is at least \(x_0\delta\) and the second at least
\(x_0^2\delta^2\) there.

For clarity, for a raw variation of maximum jet norm one let
\(A_1=\|\Delta G\|_\infty,\ B_1=\|\Delta Y\|_\infty\).
Differentiation as in
[§5](../../../FINITE_VERTICES.md#5-a-bounded-test-in-ordinary-jet-coordinates)
gives
\[
\begin{aligned}
 A_1&\le1+3x_0+x_0^2B_1/2,&
 \|\Delta Q/Q\|_\infty&\le4x_0 A_1,\\
 \|\Delta W\|_\infty&\le7B_1+44 A_1,&
 B_1&\le11+x_0(14B_1+228A_1).
\end{aligned}
\]
Here \(7\cdot20\cdot5\cdot4x_0<44\) accounts for both numerator
and denominator in \(W\), and \(|\Delta Y(0)|\le11\).
Thus \(A_1<2,\ B_1<50,\ \|\Delta W\|_\infty<1000\).
The same adjoint integral bound as in §5 gives
\(\|b\|_\infty<25,\ \|\Delta b\|_\infty,\|\Delta b_x\|_\infty<2000\)
from \(\|\Delta b_2\|_\infty,\|\Delta b_{2,x}\|_\infty<1000\)
for its axis quadratic \(b_2\).

In physical time \(t=\sqrt2 s\), set
\[
 C=\sqrt{Q/2},\quad R_f=Q_x/(4C),\quad a_f=CG_x/G,\quad
 L=b/G^2,\quad p_f=C(G_x/G+b_x/b),\quad J=KG/b^2 .
\]
These are ordinary smooth functions at the cut. Both \(G^{-1}\)
and \(b^{-1}\) are below \(e^{100}\) there. Substitution as in §5
bounds the physical variations for (3) by \(e^{500}\), including
the factor at most 4 in the raw variation. The constraint and its
derivative also hold at the zero faces by continuity from positive
jets at fixed positive volume.

## 3. Soundness of the two finite tests

At a search node let the padding exponent be \(q\ge128\). If
\(n\ge\max(j_0,512q)\), then \(N=n\gamma\ge40q\). At a failure
as in §1 both (3) annihilate the reduced matching residual.
The bounds in §2 allow the
[comparison lemma](effective_shadow.md#2-a-stable-trajectory-with-a-corrected-tangent)
at \(s_0\), since the left end in its cut formula is 5 by the finite
vertex theorem. Differentiating at fixed volume adds only a flow
tangent to a fixed-time derivative. There is an exact constrained
trajectory approaching the positive equilibrium, and for each (3)
a fixed-\(K\) tangent to its stable manifold. At \(x_0\) the state
and the corresponding variation differ componentwise from those of
the finite solution by at most \(e^{-N/40}<2^{-q}\).

Enlarge the initial physical data and the tested variation by
\(2^{-q}\) in every component. Propagate from this cut in elapsed
physical time. One can omit \(J\), which does not enter the other
five equations. In the following formulas write \(R,p,a\) for
\(R_f,p_f,a_f\). The [physical equations](../../../VERTEX_FLOW.md#2-entry-in-six-physical-variables)
are
\[
\begin{aligned}
 R'&=(3G-1)/2-R^2,& G'&=Ga,& a'&=G-1+L/2-Ra,\\
 L'&=L(p-3a),& p'&=Rp-Z,& Z&=p^2/4+3(a-p/2)^2,\\
 J&=K/(G^3L^2),&&& 4Rp&=6G+L+J-4+2Z .
\end{aligned}                                                    \tag{4}
\]
No assumption that all perturbed data satisfy the constraint is
needed. The enlarged box contains **one** corrected trajectory and
tangent that do. Any successful enclosure of the full initial box
contains that pair at every trial cut, including times beyond the
incoming comparison interval. The comparison error is added once,
at the start. After this point there is no need to bound a difference
from the original finite match.

* **State test.** Exclude if a whole enclosure has \(p<0\),
  \(G^3L>A\), or \(R<0\) and \(2R^2>1\). One may also exclude
  \(G<0\) or \(L<0\). Indeed \(G,L>0\) on the corrected trajectory
  by (4) and their positive limits. For \(w>0\) satisfying \(w'=Rw\),
  \((p/w)'=-Z/w\le0\) and \(p/w\to0\). Hence \(p\ge0\) and
  \(G^3L\) increases weakly to \(A\). At negative \(R\) the constraint
  gives \(6G<4\), whence \(R'<1/2-R^2\). A value below
  \(-1/\sqrt2\) cannot return to the positive end.
* **Cone test.** Convert state and variation by the formulas of
  [MID_CONE §1](../../../MID_CONE.md#1-statement), holding \(m\)
  fixed. Use its first row with strict inequalities, allowing either
  sign of the varied canonical pressure. The test contradicts tangency
  for the corrected trajectory. The proof there uses only a constrained
  stable future and the linearized constraint, so it applies without
  a regular past. In the soundness implication \(K>0\). Values at
  \(K=0\) enter the termination argument only.

A node needs only one successful test for one of (3). An unsuccessful
enclosure, loss of an auxiliary denominator or expiry of a time budget
does not exclude a point.

## 4. Absence of a state event forces a stable half-line

Take any **exact** input in (2), now without padding. Assume no strict
state event occurs after the cut on its maximal forward interval.
This is the exhaustion argument of
[the half-line test](halfline_order.md#3-finite-witnesses-without-computing-the-limiting-graph)
with the zero faces included. In the notation (4),
\(U=\log(G^3L)\) satisfies
\[
 U(x_0)\le U\le\log A,\quad R\ge-1/\sqrt2,\qquad
 (Re^{-U})'=e^{-U}\left(\tfrac12-R^2-(L+J+2Z)/4\right).
\]
This bounds \(R\) above, since \(Re^{-U}\) decreases for \(R\ge1\).
Completing the square gives
\[
      6G+L+J+(p-4R)^2/2+6(a-p/2)^2=4+8R^2 .
\]
All variables are bounded. The lower bound on \(G^3L\) bounds
\(G,L\) away from zero even if \(J=0\). Thus (4) extends globally.

Every sequence of translates to late times has a subsequence
converging on compact intervals to a bounded full-line solution.
In each limit \(U\) is constant by monotonicity and boundedness,
hence \(p=Z=a=0\). Thus \(G\) is constant, \(L=2-2G\),
\(J=2-4G\), and \(K=k(G)\). The Riccati equation for \(R\)
forbids \(G<1/3\) on a bounded full line, and equality is excluded
by \(K\le K_b\). Hence \(G=m\), including \(m=1/2\) when \(K=0\).
It follows that the original \(G,L,J,p,a\) converge to these values.
Also \(R'=\gamma^2/2-R^2+o(1)\) forces \(R\to\pm\gamma/\sqrt2\).
Indeed any intermediate value strictly between the liminf and limsup
other than these two roots would admit crossings in both directions
arbitrarily late, whereas its derivative has fixed strict sign there.

The negative limit is impossible. In proper distance \(s\) put
\(r=2\sqrt2R,\ v=\sqrt2 a\). The scalar mode satisfies
\[
 \Gamma=\binom{Q G_{xx}/G}{Q^{3/2}G_{xxx}/G},\qquad
 \Gamma_s=\begin{pmatrix}r-v&1\\-10G&-3r/2\end{pmatrix}\Gamma .
\]
The system follows from §2. The mode is bounded by the
[shell identities](../../../EFFECTIVE_TRANSFER.md#2-uniform-coordinates-on-the-energy-shell),
which also hold by continuity at \(K=0\). For the negative limit the
matrix has limiting eigenvalues
\(\gamma/2\pm i\sqrt{25-35m}/2\). In a fixed real basis giving a
rotation plus \((\gamma/2)I\) at the limit, the squared norm grows
at rate at least \(\gamma/2\) for all sufficiently late \(s\), unless
the mode vanishes identically. Vanishing would give \(S=0\) by
uniqueness back to every positive \(x\) and continuity at the axis.
This contradicts (2).

We have therefore obtained a nonconstant stable cap approaching
\(E_+\). The coordinate \(x\) extends to infinity as \(\sqrt Q\)
grows exponentially. Section 2 gives the required positive interior
all the way back to the regular or limiting axis. For \(K>0\) this is
exactly the class of
[regular stable half-lines](../../../ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines).
For \(K=0\) the jets are on an open face, since exactly one vanishes.

## 5. Transversality eventually satisfies the strict cone

For \(K>0\) the [full projection theorem](../../../FULL_PROJECTION.md#1-exhaustion-of-the-limiting-section)
gives a nonzero fixed-\(K\) derivative of the stable test at this
nonconstant shot. At \(K=0\) use the
[three-face theorem](../../../TAIL_FACES.md), which gives a transverse
radial direction on the face. Its exceptional ray \(g=0,D=2P\)
would have \(S=0\). In either case at least one of (3) is transverse
since these vectors span the fixed-level plane.

For the rest of this section \(R,p,U,E,Z\) denote **canonical**
variables of [MID_CONE](../../../MID_CONE.md#1-statement), with
canonical time \(\tau\) given by \(d\tau=\gamma e^\chi ds\).
Put \(\Omega^2=6-8m\), \(h=m(1-m)/(2-m)\). At \(E_+\) the canonical
state is \((1,0,0,0,0)\). Directly from the
[exponential potential](../../../ADS_CANONICAL.md#2-the-slow-equations)
at that point,
\[
 D_U=2,\quad D_E=D_{UE}=0,\quad
 D_{UU}=6h,\qquad D_{EE}=6\Omega^2 .
\]
These identities are algebraic for the full range here through
\(m=1/2\). Eliminate \(U\) by \(2Rp=D+3Z^2\), so
\(\delta U=\delta p\) at equilibrium. In coordinates \(p\) and
\(y=(R-1,E,Z)\) the linearization is
\[
 \dot{\delta p}=\delta p,\qquad
 \dot{\delta y}=B\delta y+c\delta p,\quad
 B=\begin{pmatrix}-2&0&0\\0&0&1/\gamma\\0&-\Omega^2/\gamma&-1\end{pmatrix},
 \qquad c=(3h,0,0)^{\mathsf T}.
\]
Dots here denote canonical time. All eigenvalues of \(B\) have
negative real parts. For transport at fixed physical elapsed time
the canonical field is multiplied by \(\gamma e^\chi/\sqrt2\).
Its derivative at equilibrium is multiplied by the constant
\(\gamma/\sqrt2\), since the field itself vanishes. Thus the same
limiting matrix applies in the **constant** time rescaling
\(\gamma t/\sqrt2\) of physical transport. This avoids any change
of the tangent by a variable time shift.

Write the local stable graph as \(p=\psi(y)\). It is smooth with
\(\psi(0)=D\psi(0)=0\) by the displayed linearization. Put
\(w=p-\psi(y)\). Invariance makes the equation for \(w\) a smooth
multiple of \(w\) with coefficient tending to 1. Along the stable
shot the transverse variation has \(\delta w\ne0\) at every late
cut, and \((\delta w)'=(1+o(1))\delta w\) in the constant rescaling.
Dividing the remaining equations by \(\delta w\) gives
\[
 \eta'=(B-I+o(1))\eta+c+o(1),\qquad \eta=\delta y/\delta w .
\]
Hence \(\eta\to(I-B)^{-1}c=(h,0,0)^{\mathsf T}\).
Indeed after subtracting this vector the forcing tends to zero
and the homogeneous evolution decays exponentially by variation
of constants on a sufficiently late tail. Also
\(\delta p/\delta w=1+D\psi(y)\eta\to1\). Consequently
\[
       (\delta R,\delta E,\delta Z)/\delta p\to(h,0,0).
\]
Since \(0<h\le1/6\), the row-one bounds
\[
 \begin{gathered}
 -U<.30,\qquad .80<R<1.25,\quad
 \mathcal S(E,Z)^2<.20^2,\quad
 \mathcal S(x,y)^2=\Omega^2x^2+y^2+\gamma Rxy,\\
 \delta p\ne0,\qquad |\delta R|<.75|\delta p|,\qquad
 \mathcal S(\delta E,\delta Z)^2<.40^2(\delta p)^2
 \end{gathered}
\]
hold strictly at every sufficiently late finite cut. This argument
uses the limit of the variation along the exact axis solution only.
It requires no rate uniform in the initial jets.

## 6. Termination and topology

At every exact point of a closed chart there is now a strict witness
at finite elapsed time, either a state event or the cone for one of
the two variations. The witness persists on an open time interval
within the lifetime of the solution by continuity. Its cut is allowed
to depend on the point.

Consider any infinite path in the subdivision tree of the
[unrestricted search](effective_enclosures.md). The nested boxes
shrink to a point, \(q\to\infty\), and the testing horizon tends to
infinity. A point outside (2) or violating the largest-jet chart
condition is eventually discarded by a strict domain inequality.
Otherwise fix a finite closed time interval ending inside the witness
interval for that point. By the convergence of the
[germ enclosure](effective_germ.md) and the
[forward enclosure procedure](effective_enclosures.md), the initial
boxes including the \(2^{-q}\) padding shrink to the exact cut data,
and the search detects the strict test in finite depth. Only
convergence on this one bounded interval of existence is used.
This contradicts the infinite path. A finitely branching tree with
no infinite path is finite, so all three charts terminate. A run
stopped with any unproved leaves gives no cutoff.

With (1), §3 applies on every leaf and excludes all non-affine
failures for \(0<K\le K_b\). By the
[upper-band continuation proof](effective_band.md#3-counting-by-continuation)
we have \(K_b<K_n\). The two affine marks are regular on this
lower range by [resonance transversality](../../../COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).
Lift the angular coordinate by a smooth field tangent to the two
marked sections. Fixed-order compactness on every \([K',K_b]\),
\(K'>0\), ensures its flow identifies the entire lower range with
the product of the marked fiber at \(K_b\) and \((0,K_b]\).
Attaching this open collar to the upper disk proves (1) with an
open completed disk and exactly one marked circle at every lower
level. The zero faces were used in the termination proof only. No
singular \(K=0\) data are added to this space, and this counts fibers
with the slope ratio free.
