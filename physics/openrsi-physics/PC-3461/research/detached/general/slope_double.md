# Prescribing a small initial curvature with the angular constant free

Use the [two-point formulation](halfline_order.md) for regular half-lines
tending to \(E_+\), in unit inward slope at the axis. In particular
\[
 g=G(0),\quad P=G_x(0)+2g(1-g),\quad D=\frac K{2gP},\quad
 S=-G_{xx}(0)=2(1-g)(P-g)-D,\qquad X=\partial_P+2(1-g)\partial_D .
\]
The angular constant ranges over the entire interval \(0<K<32/729\).
The residual \(\Phi\) is actual minus stable log-volume velocity on a
late cut. Write \(m\in(1/3,1/2)\) for the upper root of
\(K=8m^3(1-m)^2(1-2m)\).

**Theorem.** There is a single \(\sigma>0\) such that **every** regular
stable half-line with \(|S|<\sigma\) satisfies \(X\Phi>0\). Independently
of \(\sigma\), the same strict inequality holds whenever
\(1-2^{-23}\le g<1\), for any \(S\). Thus in each of these regions
the pair \((g,S)\) specifies at most one stable half-line, including
its angular constant.

For sufficiently small nonzero \(|S|\) one can also decide existence
as follows, with the endpoints defined in §§3–4.

| Prescribed curvature | Exactly the values of \(g\) giving a solution |
|---|---|
| \(S>0\) | \((0,g_0(S))\) |
| \(S<0\) | \((0,g_0(S))\ \cup\ (g_1(S),g_2(S))\) |

Here \(g_0(S)=1/2-S/3+O(S^2)\). The second interval lies near
\(1+S/2\) and has width asymptotic to a positive constant times
\(|S|^{(1+\sqrt5)/2}\). All these solutions vary locally analytically
in \((g,S)\). At \(S=0\) the only solutions are constant and require
\(1/3<g<1/2\). The second interval is a statement about a slice of
the stable data. It does not imply a detached family of finite matches.

The proof combines existing passage results, including computer-assisted
estimates, with a compactness argument at vanishing curvature. It gives
no numerical size for \(\sigma\). The subsequent
[weighted passage estimate](contact_small.md) proves the strict
sign for \(|S|\le10^{-5000}\). [The checks](slope_double.py) cover
the algebra only. The proof is outside Lean.

## 1. An explicit strip at large initial warp

Suppose \(g\ge1-2^{-23}\). We will show \(P+D<2^{-24}\), so the
[vertex certificate](halfline_vertex.md) gives \(X\Phi>0\).
Put \(\eta=-\log G\ge0,\ \mu=G^3 L,\ L=P(x)/G\). The regular equations
and the [volume identities](halfline_order.md#3-finite-witnesses-without-computing-the-limiting-graph)
give
\[
 Q_{xx}=6G-2,\quad (Q\eta_x)_x=2-2G-L,\qquad
 \mu_x\ge0,\quad (\mu_x/G^3)_x=-3L\eta_x^2 .
\]
For the last identity, substitute \(p=\sqrt Q(\log\mu)_x\),
\(v=-\sqrt Q\eta_x\) and \(r=Q_x/\sqrt Q\) into
\(\sqrt Q\,p_x=rp/2-p^2+3pv-3v^2\).
The stable half-line has unbounded \(x\) since \(Q_x/\sqrt Q\) tends
to a positive limit at infinite proper distance.

**Comparison interval.** For \(0\le x\le N=3\cdot2^{22}\) we claim
\[
 \eta(x)\le\Theta(x)=\frac{(1+4x)^{5/8}}{2^{23}-1}<1/120.
\]
Indeed \(\eta(0)<\Theta(0)\). Up to a first contact we have
\(Q\ge q_0=x+1.97x^2\) and \((Q\eta_x)_x\le2\eta\).
Also \((q_0\Theta_x)_x\ge2\Theta\) by expansion, so integration
gives \(\eta_x<\Theta_x\), excluding contact.
For every \(x\ge1\) we have \(Q\eta_x\ge-6x\eta(x)\).
Otherwise on \(x\le z\le4x\) the inequality
\(Q(z)\eta_x(z)<-(8x-2z)\eta(x)\) persists by decrease of \(\eta\).
Using \(Q(z)\le3z^2\) there gives
\(\eta(4x)<\eta(x)(1-(6-2\log4)/3)<0\).
In particular
\[
 \int_0^N L\,dx\le 2N/120+6N/120=N/15 .
\]

**Volume growth.** On \(1\le x\le N\) set
\(v=-\sqrt Q\,\eta_x,\ r=Q_x/\sqrt Q,\ p=\sqrt Q(\log\mu)_x\).
Then \(v\le4.5\eta\), and \(r^2\le8+1/Q\) by integration of
\(2Q_xQ_{xx}\le8Q_x\). Hence \(R=\sqrt{8+1/Q}+13.5\eta\) satisfies
\[
 Rp\ge(r+3v)p=p^2+3v^2+6G+L+J-4\ge p^2+2-6\eta,
 \qquad J=K/(G^3L^2)>0.
\]
The smaller quadratic root gives
\(p\ge\sqrt2-1/(2\sqrt Q)-5.2\sqrt\eta\), since
\(R^2/4-2+6\eta\le1/(4Q)+5.2^2\eta\).
Also \(\Theta(x)/\Theta(N)\le(21x/(16N))^{5/8}\), giving
\(\int_1^N\sqrt\eta\,dx/x\le(21/16)^{5/16}(16/5)/\sqrt{120}<.32\).
Using \(Q\le x+2x^2\) for the positive term in \(p/\sqrt Q\),
and \(Q\ge1.97x^2\) for the other two, use
\((1+1/(2x))^{-1/2}\ge1-1/(4x)\) and integrate to obtain
\[
 \log\frac{\mu(x)}{\mu(1)}
 \ge\log x-\frac14-\frac1{2(1.97)}-\frac{5.2(.32)}{\sqrt{1.97}}
 >\log x-\log7 .
\]
Thus \(N/15\ge\int_1^N\mu\,dx\ge\mu(1)(N^2-1)/14\), so
\(\mu(1)<1/N\).

Finally on \([0,1]\) we have \(G>.99,\ L<2/N\) and hence
\(|\eta_x|\le1/60\) by the integrated equation for \(\eta\).
Writing \(\pi=\mu_x/G^3\) gives
\[
 \pi(0)=\big((6g-4+P/g)P+2D\big)/g>1.9(P+D),\qquad
 \pi_x\ge-\mu(1)/1000 .
\]
The first equality is the regular axis velocity formula.
Integration gives \(\mu(1)\ge.99^3(\pi(0)-\mu(1)/1000)\), so
\(P+D<2\mu(1)/3<2^{-24}\).

## 2. Uniformity as the initial curvature vanishes

Suppose a sequence of stable shots satisfies \(S\to0,\ X\Phi\le0\).
The [constant-shot derivative](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative)
excludes constant shots. Pass to a subsequence on which \(K\) converges.

* For \(K\to32/729\), the
  [whole upper strip](halfline_comparison.md#5-the-whole-upper-strip)
  gives strict positivity.
* On compact subintervals of \(0<K<32/729\), the
  [stable compactification](../../../ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines)
  gives a regular limiting axis. With \(S=0\) it is affine, so it is
  either constant or the double end at \(g=1-2m\). The
  [two endpoint normal limits](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative)
  give strict positivity of both pure log responses near each limit.
  Their positive combination gives strict positivity on \(X\).

It remains to treat \(K\to0\). We give details because an estimate
at each fixed positive \(K\) would leave this corner open.

**Approximation at the successive levels.** At each fixed \(K_i>0\)
use the [finite approximation](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative)
of the given nonconstant stable shot by exact matched profiles at
that same \(K_i\). In the coordinates
\[
 x_0=-\log(4PD^2),\qquad h=-\tfrac12\log P,\qquad T=\log K
\]
choose orders \(n_i\to\infty\) so the errors in raw jets and in
oriented Euclidean unit normals tend to zero. This is possible
since the coordinates are regular at each positive level and
the oriented finite defining functions converge in \(C^1\) there.
Also require \(\mathfrak r_i=\log(\kappa_R/\kappa_L)>0\) and
\(g_L|W_L|\ge g_R|W_R|\). Indeed at each fixed level the ratio
diverges and the right cap approaches the affine double end,
whereas the specified left curvature is nonzero. There is no
uniform rate of approximation assumption here.

The [zero-level cap classification](../../../TAIL_ZERO.md#2-limiting-caps-and-decomposition-of-long-profiles)
now gives bounded jets and a subsequential limiting left cap. Its
scalar germ has \(S=0\) so \(G\) is affine. The three possibilities
for such jets are
\[
 (g,P,D)=(1,0,0),\quad (1/2,1/2,0),\quad (0,1/4,1/2).
\]
Indeed the vertex list leaves only the first point since the two
other vertices have just \(P\) or just \(D\) positive. An affine face
tending to \(E_+\) gives the second point by the
[face test](../../../TAIL_ZERO.md#analytic-one-sided-test-on-a-face).
A face tending to \(E_-\) is the double end. A left cap tending to
\(A_-\) does not occur in the
[long-profile alternatives](../../../TAIL_ZERO.md#how-many-transitions-can-occur).

The first point is covered by §1 and the second by the
[small volume gap](halfline_comparison.md). For the double end the
finite profiles must have **two long sides**. In a one-sided profile
the double end is the terminal cap and the incoming cap has the
smaller slope, by the face and vertex slope formulas (8), (13) in
[the zero-level analysis](../../../TAIL_ZERO.md). Hence a left double
end in a one-sided profile would require \(\mathfrak r_i\to-\infty\).
In the two-sided case \(a_{n_i}-|\mathfrak r_i|\to+\infty\) by the
[uniform central range](../../../TAIL_ZERO.md#uniform-range-of-the-two-sided-calculation),
where \(a_n=(n+1)\pi\sqrt{3m-1}/\omega\), \(\omega=\sqrt{25-35m}/2\).

The [central derivative estimates through zero](curvature_zero.md#1-two-long-segments-including-arbitrarily-small-positive-k)
give tangent vectors to the finite matched surface in \((x_0,h,T)\)
of the form
\[
 (o(1),1,0),\qquad (o(1),o(1),1).
\]
These use \(x_{0,t}/h_t\to0\) and \(K\partial_K(x_0,h)=o(1)\)
at fixed lifted indices and angle. The finite oriented normal is
positive on \(P\partial_P=(-1,-1/2,1)\) and
\(D\partial_D=(-2,0,1)\) by the same estimates and the
[finite orientation](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative).
Thus its unit limit is \((-1,0,0)\). By approximation this is
also the oriented stable unit limit. Its evaluation on
\[
 X=\frac1P P\partial_P+\frac{2(1-g)}D D\partial_D
\]
tends to \(4+8=12>0\), a contradiction.

This proves the uniform assertion. For each prescribed pair in the
theorem, every zero of the [global residual](halfline_order.md#1-a-global-signed-residual-and-its-terminal-sign)
crosses strictly upwards on its single allowed slope interval.
There is at most one, and any such solution is locally analytic by
the implicit function theorem. For \(S=0\) use affine rigidity directly.

## 3. Existence on the lower interval

For any compact subinterval of \(0<g<1/2\) and all sufficiently
small nonzero \(|S|\), the quantity \(b=g+S/(2(1-g))\) satisfies
\(0<b<g(4-6g)\). The [axis potential test](halfline_order.md#5-a-region-of-existence-and-uniqueness)
gives existence there. For a compact subinterval of \(1/2<g<1\)
there is no solution for sufficiently small \(|S|\), since \(P>b\)
would give \(g^2P>1/8\).

**At \(g=0\).** Use a fixed trial slope \(P=1/8\). As
\((g,S)\to(0,0)\) with \(g>0\), the trial has \(D\to1/4\),
\(K\to0\) and \(g^2P\to0\), so it lies in the open slope interval.
Its limiting scalar solution is
\[
 G=x/8,\qquad Q=x-x^2+x^3/8 .
\]
The first positive zero \(4-\sqrt8\) of \(Q\) is simple, so at a
fixed interior point before that zero \(Q_x/\sqrt Q<-2\).
The [regular scalar germ](../../../ADS_COMPONENTS.md#3-finite-topology-all-the-way-to-zero-with-comparable-slopes)
and continuation on a compact positive segment preserve this event.
Indeed \(G_x>1/16\) through the segment and \(Q_x>0\) near the axis
for sufficiently close data. The remaining positive factor \(L\)
cannot vanish while \(G,Q>0\) by the
[polynomial first integral](halfline_order.md#4-an-interval-test-of-ordered-input-pairs).
The finite witness gives negative residual for \(S\ne0\), and the
positive upper sign gives existence. On the resulting solutions
\(K/g\to1/4\) jointly as \((g,S)\to(0,0)\), since the sole limiting
jet in §2 with \(g=0\) is \((0,1/4,1/2)\). Positive interior levels
are excluded by compactness and the upper endpoint by the
[stable corridor](../../../STABLE_CORRIDOR.md).

**At \(g=1/2\).** Every stable shot approaching \((g,S)=(1/2,0)\)
must have \(P\to1/2,\ D\to0,\ K\to0\) by \(P>b\) and the volume
bound. Use the [analytic face test](../../../TAIL_ZERO.md#analytic-one-sided-test-on-a-face)
in coordinates \(g,S,K\), solving \(D=K/(2gP)\) and the curvature
identity for \(P,D\) near this jet. At the limiting point
\[
 dD=2\,dK,\qquad dP=dg+dS+2\,dK .
\]
The constant-shot normal in §2 is a positive multiple of
\((6m-2)d\log(g^2P)+dK/(gP^2)\). This formula extends up to a
positive factor through \(K=0\) by continuity along constant shots
and the nonzero limiting differential of the analytic face test.
Substitution gives
\[
 d\Phi\ \propto\ 6\,dg+2\,dS+12\,dK .
\]
Thus the zero surface is \(K=\kappa(g,S)\) with derivatives
\(-1/2,-1/6\) at \((1/2,0)\). The positive part is exactly
\(g<g_0(S)\) locally, where \(\kappa(g_0(S),S)=0\). This gives the
stated expansion. For \(K>0\) the face construction gives a regular
stable half-line. Conversely, all near-limit stable shots use the
same face test. For example, approximate each shot as in §2. The
only finite chart with incoming jets tending to this point is the
one-sided face chart, so its residual tends to zero as the order
increases at fixed positive level. More explicitly, the chart
captures all sufficiently high orders sufficiently near this jet
with \(\mathfrak r>0\), by contradiction using the long-profile
alternatives. The term \(e_n c_n\) in (8) of the face test then
vanishes in the fixed-level limit.

## 4. The second interval and its angular profile

With \(\delta=1-g\downarrow0\), we have \(P+D\to0\).
Indeed for any fixed \(N\ge3\cdot2^{22}\), take \(g\) so close to
one that \((-\log g)(1+4N)^{5/8}<1/120\). Repeat §1 with this
\(N\) and \(\Theta(x)=c(1+4x)^{5/8}\), choosing \(c>-\log g\)
so that \(\Theta(N)<1/120\). All remaining bounds there are
uniform, giving \(P+D<2/(3N)\).
The [incoming vertex graph](curvature_zero.md#2-the-incoming-normal-at-a-degenerating-cap)
of type zero has, for some \(B,a,b_*>0\) and
\(\nu=(\sqrt5-1)/2\),
\[
 \begin{aligned}
 g&=\mathcal G(P,D)=1-B(aP+b_*D)^\nu+o((P+D)^\nu),\\
 \nabla\mathcal G&=-B\nu(aP+b_*D)^{\nu-1}
                         ((a,b_*)+o(1)).
 \end{aligned}                                                   \tag{1}
\]
The errors are uniform to both axes of the positive quadrant.
Here the axes give limiting face data only.

For clarity, this graph captures **all** stable shots near these
jets. The [unique transverse connection](../../../TAIL_CONNECTION.md)
gives a unique zero in the outgoing coordinate by the implicit
function theorem in the [vertex construction](../../../TAIL_EXTERIORS.md#2-restoring-a-regular-first-axis),
with the exponential finite-order term omitted. The map from
passage parameters to the two small jets is invertible for small
positive scale by the weighted derivative bounds used in (1).
The construction gives regular stable solutions for both small
jets positive. For exhaustion, all finite matches of sufficiently
large order sufficiently close to \((1,0,0)\) with \(\mathfrak r>0\)
use this same vertex chart. Otherwise a sequence with \(n\to\infty\)
approaching the vertex contradicts the long-profile alternatives
and the converse in the vertex construction. Now approximate any
stable shot in this smaller neighborhood by finite matches as in §2.
At that fixed positive \(K\) the passage scale stays nonzero. Their
outgoing zeros converge to the stable one by the uniform implicit
inverse and the vanishing exponential term. This proves exhaustion.

At each sufficiently small \(\delta>0\), strict decrease of
\(\mathcal G\) in both inputs gives a single arc with endpoints
\((p_A(\delta),0)\) and \((0,d_B(\delta))\). Writing
\(\varphi=1/\nu\), (1) gives
\[
 p_A\sim c_P\delta^\varphi,\quad d_B\sim c_D\delta^\varphi,\qquad
 c_P=B^{-\varphi}/a,\quad c_D=B^{-\varphi}/b_* .
\]
The derivatives with respect to \(\delta\) are asymptotic to
\(\varphi p_A/\delta,\ \varphi d_B/\delta\), respectively.
Along this arc \(D\) is strictly decreasing with \(P\), so \(S\)
increases strictly from \(S_B(g)\) to \(S_A(g)\), with
\[
 S_B(g)=-2g\delta-d_B(\delta),\qquad
 S_A(g)=-2g\delta+2\delta p_A(\delta).
\]
Both values are negative, with derivatives in \(g\) tending to 2.
Therefore for \(S<0\) close to zero the precise solution interval
near 1 is
\[
 g_1(S)=S_A^{-1}(S)<g<g_2(S)=S_B^{-1}(S).
\]
For \(S>0\) there is no such interval. With \(s=|S|/2\), inversion
gives \(g_1=1-s+o(s^\varphi)\) and
\(g_2=1-s+(c_D/2)s^\varphi+o(s^\varphi)\) since \(1<\varphi<2\).
Together with §3, compactness of the remaining closed subintervals
proves the table after decreasing \(\sigma\) if necessary.

There is a uniform leading angular profile across the narrow
interval. For \(u=(g-g_1)/(g_2-g_1)\) one has
\[
 K=2c_Pc_D s^{2\varphi}\big[u(1-u)+o(1)\big].
\]
Indeed \(\delta/s\to1\) uniformly there, and the mean value theorem
gives \(S_A(g)-S=2(g-g_1)(1+o(1))\). This difference is
\(D+2\delta(p_A-P)\), whose second term is \(o(s^\varphi)\).
Thus \(D/(c_D s^\varphi)=u+o(1)\) and (1) gives
\(P/(c_Ps^\varphi)=1-u+o(1)\). The formula for \(K\) follows.
The error is absolute in the rescaled profile, so it makes no
claim about the exact number of its critical points.

## 5. Angular response on the main interval

For fixed \(g\in(0,1/2)\), write \(K_*(g,S)\) for the angular constant
of the unique solution for small nonzero \(|S|\). By the same limiting
classification as §2, as \(S\to0\) it tends to
\[
 \begin{cases}
 K_d(g)=g(1-g)^3(1+g)^2/4,&0<g<1/3,\\
 32/729,&g=1/3,\\
 K_h(g)=8g^3(1-g)^2(1-2g),&1/3<g<1/2 .
 \end{cases}
\]
The first limit is the double end, the last is constant. At \(g=1/3\)
the zero-level and interior alternatives are impossible.

For \(0<g<1/3\), let \(P_d=(1+g)^2/4,\ D_d=(1-g)^3/2\).
The [double-end expansion (7)](../../../ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines)
gives \(\log(g^2P)-U_d(K)=O(S^2)\), where
\(U_d(K_d(g))=\log(g^2P_d(g))\). The estimate is locally uniform
in \(K\) by the central estimates on compact angular bands.
With \(g\) fixed and \(D=2(1-g)(P-g)-S\), write
\(K_P=2g(D+2(1-g)P)\), \(K_S=-2gP\) for partial derivatives.
At the double end
\[
 1-K_P P_d U_d'(K_d)=-\frac{(g+1)(g+3)}{(g-1)(3g-1)}\ne0.
\]
Taylor expansion, using this nonzero linear coefficient first to
bound \(|K-K_d|=O(|S|)\), gives
\[
 K_*(g,S)=K_d(g)+
 \frac{g(g-1)(g+1)(3g-1)}{2(g+3)}\,S+O(S^2).
\]
The linear coefficient is positive. At \(1/3<g<1/2\) instead, the
constant-shot differential with \(P_h=2g(1-g)\) gives
\((6g-2)dP/P_h+dK/(gP_h^2)=0\), hence
\[
 K_*(g,S)=K_h(g)-\frac{gP_h(6g-2)}{2-g}\,S+O(S^2).
\]
This linear coefficient is negative. These expansions are for
fixed \(g\) away from the coalescence at \(1/3\).
