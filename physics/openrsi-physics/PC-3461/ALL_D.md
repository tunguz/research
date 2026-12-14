# Small signed directions at every angle

Use the regular half-lines tending to \(E_+\), with ordered axes
and unit inward slope. Set
\[
 \begin{gathered}
 1/3<m<1/2,\quad K=8m^3(1-m)^2(1-2m),\quad B_A=2m^3(1-m),\\
 g=G(0),\quad P=G_x(0)+2g(1-g),\quad
 D_0=G_{xx}(0)+2(1-g)(P-g),\qquad K=2gPD_0,\\
 U=\log(g^2P),\quad V=\log B_A-U,\qquad
 c=\frac{\log(\widehat g/g)}{V}.
 \end{gathered}
\]
Here \(\widehat g\) is the affine jet with the same \(U,K\),
as in [the direction projection](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole).
The notation \(D_0\) denotes a jet. The point \(D\) denotes the
affine double end.

**Theorem.**

1. There is an absolute \(c_0>0\) such that at every \(0<K<32/729\),
   each \(0<|c|\le c_0\) gives exactly one nonconstant stable shot.
   It is simple at fixed \(c\) and lies on the arc from \(D\).
2. For any \(0<\delta<1/3\), for all sufficiently small \(K>0\)
   the same statement holds on
   \[
              -1/3+\delta\le c\le1/6,\qquad c\ne0.              \tag{1}
   \]
3. If there are stationary points of this projection as \(K\downarrow0\),
   any limiting jet, after passage to a subsequence, must be on
   one of the following **open faces** of the zero-constant problem.
   The function in the last column must have a stationary point
   on the regular stable face curve at that jet.

| Face | Limit of \(c\) | Function |
|---|---|---|
| \(P=0,\ g,D_0>0\) | \(-1/3\) | \(4g^2(2g+D_0)\) |
| \(D_0=0,\ g,P>0\) | \(<-1/3\) or \(>1/6\) | \(\log(P/g)/[-3\log(8g^2P)]\) |

Stationarity here means vanishing of the derivative of the analytic
stable test in \(U\) at fixed \(c,K\), even if both jet derivatives
vanish. The results apply to **all** nonconstant regular stable
shots, including any components missed by continuation from an end.

The constants in parts 1 and 2 are existential. The earlier
[polar estimate](POLAR_STABLE.md) gives an explicit but very small
ordinary jet box about \(D\). Here the global small-direction
statement requires treating jets far outside that box as \(K\)
tends to zero. A key point is the control of fixed-direction
variations when two of the three jets tend to zero at unrelated
rates. The proof uses earlier computer-assisted theorems and
[one additional finite calculation](all_d_face.cpp). It is
outside Lean.

The [projected \(P=0\) calculation](ALL_D_P.md) excludes the
first row. The [remaining face and small-\(K\) theorem](ZERO_DIRECTION.md)
excludes the second row for possible stationary limits and obtains
the full count for all sufficiently small positive \(K\).

## 1. The projection in jet coordinates

Put \(b=g^2P\) and
\[
 T=\widehat g^3/b=
       \frac{2(1-\widehat g)g}{D_0+2(1-\widehat g)g},\qquad
 \chi=\frac{2-T}{3+\widehat g(1-T)/(1-\widehat g)} .
\]
The first identity follows from
\(4(1-\widehat g)b(b-\widehat g^3)=K\widehat g^3\).
Thus \(\chi=d\log\widehat g/dU\) at fixed \(K\),
\(0<T<1,\ 1/3\le\chi\le2/3\), using
\(\widehat g\le m\le1/2\).
The direction under test has \(\dot U=1,\ \dot c=\dot K=0\).
With \(s=\chi+c\) its action on the three jets is exactly
\[
 \dot{\log g}=s,\qquad \dot{\log P}=1-2s,\qquad
                         \dot{\log D_0}=s-1 .                   \tag{2}
\]
At \(D\), for \(a=3m-1,\ g_D=1-2m,\ v=G_x(0)\) and
\(\mu=(v-a^2+3a(g-g_D))/a^2\), one gets the simplification
\[
 \left.\dot\mu\right|_{D}=-\frac{m(1-m)}{a(2-m)}.
\]
Indeed \(P_D=(1-m)^2,\ T=g_D/P_D,\ c=0\), so
\(a^2\dot\mu=P_D(1-2\chi)-(1-m)g_D\chi\).
This tends after division by \(a^2\) to \(-1/3\) as \(m\uparrow1/2\).

Three useful exact identities are
\[
 \begin{aligned}
 3Vc&=\log\frac{2(1-\widehat g)P}{D_0+2(1-\widehat g)g},\\
 6V(c-1/6)&=\log\frac{T^2P^3}{B_A},\\
 3V(c+1/3)&=\log\frac{2(1-\widehat g)B_A}
                     {g^2(D_0+2(1-\widehat g)g)} .
 \end{aligned}                                                   \tag{3}
\]
In particular, on bounded jets with \(K\to0,\ V\to\infty\),
\[
              -1/3-O(1/V)\le c\le1/6+O(1/V).
\]
This follows by bounding the last argument from below and the
middle one from above. Also \(\widehat g\to0\) since
\(\widehat g^3\le b\).

## 2. Limits at zero angular constant

Suppose \(K\to0\) along stationary shots. We use the compactness
and passage descriptions of [the zero-constant analysis](TAIL_ZERO.md#2-limiting-caps-and-decomposition-of-long-profiles)
and [the face theorem](TAIL_FACES.md). Here is why they apply
directly to the present half-lines.

* The jets are bounded by the [initial jet estimate](TAIL_FACES.md#1-the-finite-domain)
  and \(0<G<1\). Positive proper distance from the axis gives
  locally uniform bounds on \(r=Q_x/\sqrt Q\) by the forward and
  backward Riccati inequalities, and hence on the state by the
  energy. At the far end the available distance is infinite.
  The same scalar germs give the limiting cap, with \(G>0\) at
  positive distance, and the [list of complete orbits](TAIL_ZERO.md#1-complete-limiting-trajectories)
  applies to translates escaping the axis.
* The log volume is increasing on each shot. Thus an open-face
  limit with \(L>0\) can tend only to \(E_+\) or \(E_-\).
  The latter gives exactly \(D\) at \(K=0\), with jets
  \((0,1/4,1/2)\). This case is excluded by
  [the ordinary jet box](POLAR_STABLE.md) for all late indices,
  since \(v\to1/4,\ \lambda=G_{xx}(0)\to0\).
  In the first case the local analytic stable test extends
  across the face as in [the one-sided test](TAIL_ZERO.md#analytic-one-sided-test-on-a-face).
  Necessity of this test nearby follows from the same first-exit
  argument. There is no nonconstant bounded complete orbit
  starting at \(E_+\). The homogeneous limit
  \((g,P,D_0)=(1/2,1/2,0)\) is excluded by
  [the upper-volume estimate](UPPER_DISCRIMINANT.md).
* A limit with \(L=0\) has exactly one positive jet and is one
  of the three vertex caps tending to \(A_+\). The limiting cap
  and vertex assertions use only the finite-distance compactness
  and half-line argument just cited. The all-zero jet would give
  \(G\equiv0\) by scalar uniqueness. Departure from a neighborhood
  of \(A_+\) must occur since each shot tends to \(E_+\).
  Translating to first exit after approach to \(A_+\) gives the
  connection \(A_+\to E_+\). There is no further departure by the
  same complete-orbit list. This is exactly the setting of
  [the passage chart](TAIL_ZERO.md#4-a-one-sided-test-at-each-vertex-and-connection)
  with zero level in its outgoing equation. The incoming segment
  has the required uniform closeness between the two sections by
  the compactness argument there. The connection is unique and
  transverse by [the connection theorem](TAIL_CONNECTION.md).

## 3. The three open faces

**Face \(g=0\).** Here \(P,D_0>0,\ V\to\infty,\ T\to0\).
The first line of (3) implies \(c\to0\).
In the positive coordinates \((P,D_0)\) the direction (2)
therefore tends to
\[
                     -\tfrac13(P,D_0).
\]
This is transverse to the face curve by
[the radial theorem](TAIL_FACES.md), a contradiction.
In fact the rescaled \(c(U_A-U_D)\) tends to
\(\frac13\log(2P/D_0)\) since \(g=K/(2PD_0)\) implies
\(V/(U_A-U_D)\to1\).

**Face \(P=0\).** Here \(g,D_0>0,\ V\to\infty\) and
\(c\to-1/3\) by (3). The limiting vector in \((g,D_0)\)
has log components
\[
       (d,d-1),\qquad d=\frac{D_0}{3(2g+D_0)}.
\]
It is nonzero and annihilates \(4g^2(2g+D_0)\) by direct
differentiation. Since it must be tangent by analytic
continuation of the stable test, this proves the first row
of the table.

**Face \(D_0=0\).** Here \(g,P>0\). The limiting deficit
\(V=-\log(8g^2P)\) is strictly positive by the exclusion near
the homogeneous cap. Thus \(T\to1,\ \chi\to1/3\), and \(c\)
tends to the function in the second row. The direction extends
as its level tangent, nonzero since \(\dot U=1\).
To locate its value, the limiting cap satisfies
\[
                  6g+P/g-4\ge0
\]
by log volume monotonicity at the axis, or by the jet formula
before taking the limit, where the extra term is \(2D_0/P\).
For \(1/6\le g\le1/2\), this gives
\(P\ge4g-6g^2\ge1/2\), strict except possibly at the endpoints.
At \(g=1/2\) this would violate \(8g^2P<1\).

For \(0<g\le1/6\), we have \(g/P\le1/3\).
The [single-cut calculation](all_d_face.cpp) excludes the entire
box
\[
       0<P\le5/8,\qquad 0<g/P\le1/2,\qquad D_0=0 .              \tag{4}
\]
Use the [regular series and conversion](TAIL_FACES.md#4-reaching-the-first-cut-from-the-axis)
with \(r=P,\ t=g/P\), sector 1, at inward coordinate \(x=3/8\),
order 30. On each of \(16^2\) equal closed rectangles the
interval upper bound for \(p=d\log(G^3L)/d(\sqrt2 s)\) is below
\(-17/128\), contradicting \(p\ge0\). This uses the scalar
interval version of the same recursion and tail bound, with
no flow steps or derivative tests. In particular every shot
in this ratio range has \(P>5/8\). The sole positive jet
\(P_*\) at the \(P\)-vertex therefore satisfies \(P_*\ge5/8\)
by taking \(g/P\downarrow0\) along the face arc of the
[radial theorem](TAIL_FACES.md).

We conclude that \(g>1/2\) or \(P>1/2\). On this face (3)
reads \(3V(c+1/3)=-3\log(2g)\) and
\(6V(c-1/6)=3\log(2P)\). This proves the stated strict alternatives.

## 4. Tangents near a vertex

We show that the remaining limits from §2 are impossible
regardless of the value of \(c\). Let \(\theta\to\theta_*>0\)
be the dominant jet. Use
[the normalized incoming parameters](ADS_PASSAGE.md#the-regular-shooting-variables)
\[
 A_0=\epsilon(1+\rho)/2,\qquad B_0=\epsilon(1-\rho)/2,\qquad
 K=\omega^2\epsilon^2(1-\rho^2).
\]
The first two quantities are positive constant multiples of
the two small jets times \(\sqrt{\theta/\theta_*}\).
Thus \(\epsilon\to0\), and (2) gives
\[
  |\dot\epsilon|/\epsilon+|\dot\rho|=O(1),\qquad
  \dot\rho=(1-\rho^2)(\dot{\log A_0}-\dot{\log B_0})/2 .
\]
This does not require \(\rho\) to remain away from either endpoint.

Let \(z_*,j_*,h_*\) be the outgoing coordinates at \(L=s_0\)
of [the passage estimate](ADS_PASSAGE.md#4-the-passage-estimate).
They satisfy
\[
 j_*=\epsilon(c_j(z_*)\rho+o(1)),\qquad
 h_*=\epsilon^\beta(c_h(z_*)+o(1)),\qquad \beta>1 ,
\]
with derivatives in \(z_*,\rho,\epsilon\partial_\epsilon\).
The stable test on the section is
\(\Phi(z_*,j_*,h_*,K)=0\), with \(\Phi_z\ne0\) in the limit
by [transversality of the connection](TAIL_CONNECTION.md).
On a stationary shot (2) is tangent to that test. Differentiating
at fixed \(K\) gives
\[
 |\dot z_*|\le C\epsilon(1+|\dot z_*|),\qquad
                         \dot z_*=O(\epsilon).                 \tag{5}
\]
The equivalence with the original jet coordinates at positive
\(\epsilon,K\) is [the passage chart](TAIL_ZERO.md#the-incoming-graph).

Write \(\nu=(\sqrt5-1)/2\).
We will use the following consequence for the dominant jet.
\[
                  \dot\theta=O(\epsilon^\nu).                 \tag{6}
\]
In fact in the weighted variables of the passage proof, the incoming
coordinate \(z_{\rm in}\) is \(e^{-\nu T_p}U(0)\), with
\(T_p=\log(s_0/(M\epsilon))\), where \(M\) is the fixed incoming
section factor. Here \(U(0)\) denotes the weighted variable of that
proof, distinct from log volume. It is bounded with the indicated
derivatives by its uniform contraction and complex neighborhood
bounds. By [the incoming derivative (10)](ADS_PASSAGE.md#3-the-incoming-data),
\(\theta\) is analytic in \(z_{\rm in},\epsilon,\rho\) and
equals \(\theta_*\) at \(z_{\rm in}=\epsilon=0\) for every
\(\rho\). Thus (5) gives (6).

When \(\theta=g,\ \theta_*=1\) we also need the leading term
\[
       g=1-C(z_*)\epsilon^\nu+o(\epsilon^\nu),\qquad C>0,        \tag{7}
\]
with the same derivatives and \(C\) independent of \(\rho\).
To see this directly use the
[constant-profile computation (11), (17)](ADS_PASSAGE.md#evaluation-of-the-leading-terms).
It gives
\[
 U(0)=z_*Z_1(M)/(M^\nu c_+)+o(1),\qquad
 \left.\partial_\theta z_{\rm in}\right|_{\epsilon=0,\theta=1}
          =Z_1(M).
\]
The incoming coefficient cancels on inversion. Thus the coefficient
of \(\epsilon^\nu\) is \(z_*/(s_0^\nu c_+)\), nonzero at the
connection. The error estimates with derivatives follow from the
same uniform convergence and Cauchy bounds in the passage proof.
The analytic \(O(\epsilon)\) correction is of lower order.
Since \(g<1\) on the shots the limiting coefficient is negative,
which gives (7).

We apply these constraints at the three vertices. We may always
pass to a subsequence on which \(T\) has a limit.

* **\(D_0\) dominant.** Here \(T\to0\) and the first equation
  of (3) gives \(c<0\). Thus \(\dot{\log D_0}=s-1\) is bounded
  away from zero, contradicting (6).
* **\(P\) dominant.** We have \(c>0\) by (3). If \(T\to0\)
  then \(\chi\to2/3\), so \(\dot{\log P}\) stays strictly
  negative. If \(T\to\tau\in(0,1)\) then \(c\to1/6\) by (3),
  giving \(\dot{\log P}\to2(\tau-1)/3\). Both contradict (6).
  Finally if \(T\to1\) then \(D_0=o(g)\) and \(\epsilon\)
  is comparable to \(g\). The second line of (3) has right
  side tending to \(\log(8P_*^3)>0\) by §3.
  As \(\chi\ge1/3\), this gives
  \(\dot{\log P}\le-\mathrm{const}/V\) with a positive constant.
  But \(V=2|\log g|+O(1)\) and \(\epsilon^\nu V\to0\), again
  contradicting (6).
* **\(g\) dominant.** Here \(V=|\log P|+O(1)\).
  By (3) and \(1-T=O(D_0)\),
  \[
    s=\chi+c= O(D_0)-(\log 2+o(1))/V,\qquad s\to0 .
  \]
  Since \(D_0=O(\epsilon)\), (6) forces \(1/V=O(\epsilon^\nu)\).
  Thus \(P\) is smaller than every positive power of \(\epsilon\),
  and \(D_0\) is comparable to \(\epsilon\). In (2) this gives
  \(\dot{\log D_0}\to-1\), so the dominant summand of
  \(\epsilon=A_0+B_0\) has log derivative tending to \(-1\).
  Hence \(\dot{\log\epsilon}\to-1\).
  Differentiating (7) and using (5) now gives
  \(\dot g=(\nu C(z_*)+o(1))\epsilon^\nu\).
  This contradicts \(\dot g\le O(D_0)=o(\epsilon^\nu)\).

This proves the reduction in part 3.

## 5. Passing from transversality to counts

Part 3 rules out stationary sequences in (1) as \(K\to0\).
For other angular levels the following compactness argument controls
directions approaching zero.

The [upper angular strip](PROJECTED_STRIP.md) already treats all
directions when \(3m-1\le(81/1024)^2\).
If \(K\) stays in a compact interior band, the
[compactification of stable shots](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines)
and its [uniformity on bands](D_TURNS.md#4-finite-variation-in-the-angular-parameter)
apply. Alternatively, the [jet bounds](TAIL_FACES.md#1-the-finite-domain)
and \(K=2gPD_0\) bound the jets above and away from zero there.
As \(c\to0\), \(V\) is bounded so \(\widehat g/g\to1\).
Every limiting jet is affine, and the compactification gives
only \(A\) or \(D\). Neither can be a limit of stationary
shots by [the upper test](UPPER_DISCRIMINANT.md) and
[the polar test](POLAR_STABLE.md), respectively. The lower bound
on \(3m-1\) needed in the polar test is satisfied outside the
upper angular strip.

Thus a sequence of stationary shots with \(c\to0\) anywhere in
the full open angular interval is impossible, proving uniform
nonvanishing for some \(c_0>0\).
Finally, at **fixed** \(K\) the projection on each signed interval
under consideration is proper by compactness and the endpoint limits
\(|c|\to\infty\) at \(A\), \(|c|\to0\) at \(D\).
Simple zeros give local graphs, so the count is locally constant,
including one-sided endpoints. The
[graph at the double end](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole)
gives exactly one shot per sign sufficiently close to zero, since
no other affine limit is available. Hence the counts in parts 1
and 2 are one throughout the stated intervals.

## Replay of the additional check

Use the [face arithmetic assumptions](TAIL_FACES.md#7-replay-and-rounding)
with assertions enabled. From the repository root run

```sh
c++ -std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math all_d_face.cpp -o /tmp/all_d_face
/tmp/all_d_face
```

The maximum interval upper endpoint over the 256 boxes was below
(-.1334). The test uses only the weaker dyadic threshold in §3.
