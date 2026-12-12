# How the small-angular-constant arcs attach

Use the ordered normalization and the notation of
[the component analysis](ADS_COMPONENTS.md) and
[the passage proof](ADS_PASSAGE.md). These arguments refine the
finiteness theorem. They distinguish the arcs entering the two
nonconstant half-line limits and give a parity result for the
one-sided exterior problem. They do not assume simple exterior roots.

Write \(g,p,D\) for the three inward unit-slope jet coordinates
at the chosen first axis, so \(K=2gpD\). The half-line type
\(\alpha=0,1,2\) refers respectively to the limiting warp factor
being 1, vanishing linearly, or vanishing quadratically under
rescaling of the degenerating axis to unit slope. An exterior is
the unscaled limit with one degenerate end, oriented with that
end first. Let \(m\) count its interior zeros of \(W=G'''/G\).

* **All three ways of approaching a degenerate end actually occur.**
  The table below gives the original count and sign.
  In particular every fixed-sign link from one Kerr attachment to
  the other on the negative sign, at every order, must contain
  profiles whose first warp value tends to 1 as \(K\to0\).
* **At most two arcs near each nonconstant half-line and exterior
  pair.** The local positive fiber for small \(K>0\) is empty,
  one arc or two arcs, with no compact cycle contained there.
  Section 3 gives the rule from a finite Taylor calculation at the
  exterior root. The same result holds for each of the two
  nonconstant half-line choices at that root.
* **Odd parity of the exterior problem.** For every \(m\ge0\),
  the finite list of exterior roots contains an odd number of
  roots of odd multiplicity. In particular at least one root
  of each order has odd multiplicity. If there is just one
  switching arc in total, it lies on every link of the corresponding
  order and sign between the Kerr attachments.

## 1. The three types and their counts

For any fixed-order sequence with first slope tending to zero,
pass to an exterior and a half-line limit. Then
\[
 \begin{array}{c|c|c|c}
 \alpha & \text{nonzero factor in } K=2gpD
                & \operatorname{sign} W(-1)& n \\ \hline
 0&g&-&m\\
 1&p&+&m+1\\
 2&D&-&m+2
 \end{array} \tag{1}
\]
Here the sign refers to the member before taking the limit and
\(n\) is its number of interior zeros of \(W\). The nonconstant
rows were proved in
[the node transfer argument](ADS_COMPONENTS.md#8-the-node-count-at-a-degenerating-end).

For the first row use the coordinates of
[the passage estimate](ADS_PASSAGE.md#4-the-passage-estimate).
The active factor \(\theta\) there is \(g\). The incoming value of
\(z\) has the form
\[
 z(0)= e^{-\nu T}\{U_\infty(0)+o(1)\},
 \qquad \nu=(\sqrt5-1)/2,\qquad e^{-T}=M\epsilon/s_0.
\]
The limit \(U_\infty(0)\) is strictly negative by (17) of that
proof, since the outgoing reference \(z_*\) is negative. Moreover
\(\partial_g z_{\rm in}>0\) at the constant half-line profile.
Indeed the coefficient \(c_+\) in (11) there is positive by the
increasing positive Legendre solution and the leading coefficient
of \(G-1\) in the \(z\) direction. The scalar linear equation
for \(Z_1\) preserves that sign all the way to the incoming cut.
All statements hold uniformly in \(-1\le\rho\le1\). Thus
\(1-g\) is positive and comparable to \(\epsilon^\nu\) by inversion
of the incoming chart. Since \(p,D=O(\epsilon)\),
\[
 G_{yy}(0)=D-2(1-g)(p-g)>0
\]
in unit-slope coordinates. Therefore \(W(-1)<0\).

On the constant half-line, the mode normalized to 1 at the axis
has no zero. Indeed \(\widehat Q=y+2y^2\) and
\(\widehat Q_y^2/\widehat Q=8+1/\widehat Q\). Thus the
[Liouville potential](BRANCH_TOPOLOGY.md#a-quantitative-oscillation-bound)
is strictly negative throughout. A first zero is impossible by
integration by parts from the regular end, since the transformed
mode \(\widehat Q^{7/4}w\) and its derivative in the Liouville
coordinate tend to zero there. Hence the approximating \(W\) is
negative up to the fixed incoming cut by convergence of the
normalized modes. It is negative at the outgoing cut as well,
since the exterior \(W\) is negative near the degenerate end.
Between the cuts the state is close to (5) of the passage proof,
so the same potential is strictly negative there. Two zeros would
be impossible, and the two negative signs give none. The remaining
piece has precisely the \(m\) exterior zeros by smooth convergence
through the simple opposite end. This proves (1).

The same arguments give the indicated counts for **all** sufficiently
nearby positive matches of a fixed pair in the passage chart.
Indeed the incoming unit-slope jets approach the stated half-line
profile as \(\epsilon\to0\). The outgoing piece converges in the
section normalization to the specified exterior as \(j,K\to0\)
and \(z\) approaches its root. Choose the incoming cut far beyond
the half-line zeros and the outgoing cut strictly before the first
exterior zero, both with nonzero mode. Between them the sign test
with negative potential applies without a prior bound on the number
of zeros. For the nonconstant half-lines the incoming sign of \(W\)
at the cut is positive and the outgoing sign negative, giving one
intervening zero. These choices are possible independently of \(\rho\)
by (8) of the passage proof.

## 2. What every link must visit

At an ordinary simple end of an exterior with \(L=P/G>0\) in
the interior, use the following names for the cases in (9) of
the component analysis. The same notation applies at simple ends
of limits with two simple axes and \(L>0\).
\[
 \begin{array}{c|c|c}
 \text{case}& \text{orders of }G,P &\text{limiting jet data}\\ \hline
 A&(0,0)&g,p>0,\ D=0\\
 B&(0,1)&g,D>0,\ p=0\\
 C&(1,1)&p,D>0,\ g=0 .
 \end{array} \tag{2}
\]
For \(B\) the strict inequality \(D>0\) follows directly by
differentiating the formula for \(P\) at an axis with \(g>0,p=0\).
In unit-slope coordinates it gives \(P_y(0)=2D\). In \(C\) one
has \(D=2pL(0)\), where \(p\) is the limiting jet and need not
equal the value of the reconstructed limiting \(P\). At either
end of an exceptional \(L=0\) profile the jet instead has two
zero factors, as in (1), with the factor chosen according to
the local order of \(G\) there.

Fix an order and sign and, for each small \(K>0\), choose any
[link between the two Kerr attachments](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
on that side of the non-affine graph. At the first axis, its
two endpoints tend to opposite cases \(A,C\) of (2). This
follows from the affine limits with one positive endpoint warp
and one simple zero. Hence it crosses both levels
\[
              g=\sqrt{K/2},\qquad D=\sqrt{K/2}. \tag{3}
\]
Indeed in \(A\) the vanishing factor \(D\) is of order \(K\),
and in \(C\) the vanishing factor \(g\) is of order \(K\).

For **positive sign** and \(n\ge1\), every sequence of crossings
of the first level tends to degeneracy of the first slope with
half-line type 1. This follows from
[the crossing argument](ADS_COMPONENTS.md#6-which-components-contain-these-two-sectors)
and table (1). For **negative sign** and \(n\ge2\), every sequence
of crossings of that first level has type 2 by the same reasoning.

For **negative sign at every order**, consider the second level
in (3). It is impossible in a simple-end limit of (2). It is
also impossible at the exceptional \(L=0\) profiles, since for
negative sign their first axis always has a quadratic zero of
\(G\) and \(D>0\). Thus the first slope degenerates. Of the
half-line limits in (1), type 2 has \(D>0\) and type 1 has
the opposite sign. Hence the only possibility is type 0. In
particular \(g\to1\). This also shows that each of the three
rows of (1) occurs for every possible \(m\), by taking the
corresponding original sign and order. The three rows need
not use the same exterior of order \(m\).

## 3. The local nonconstant arcs

Fix one exterior of order \(m\). In the section of the passage
proof choose a local analytic defining function
\(F(v,j,h,K)\) for the opposite-end hypersurface. The coordinates
are as in (7) there, with \(v=z-z_0\) measuring displacement
from the exterior root. Its multiplicity is
\[
                 p_*=\operatorname{ord}_{v=0} F(v,0,0,0).
\]
This is a finite positive integer by isolation. It is independent
of the defining function, which is unique up to an analytic unit,
and of the regular parameterization of the unstable curve. Changing
to another sufficiently small section maps both germs to one
another by an analytic diffeomorphism, so preserves this integer.
The hypersurface has at least one of \(F_v,F_j,F_h\) nonzero at
the origin by the rank argument in section 1 of the passage proof.

We treat either \(\alpha=1\) or 2. Put \(\beta=\phi=(1+\sqrt5)/2\).
For \(K>0\), the first-axis data in this chart are a graph
\[
 h=\mathcal H(v,j,K),\qquad
 \mathcal H(v,j,K)=\{C+o(1)\}r^\beta,\qquad
                  r^2=a j^2+bK,\qquad a,b>0,\ C<0 . \tag{4}
\]
Here \(a=c_j(z_0)^{-2},\ b=\omega^{-2},\ C=c_h(z_0)\)
in (13), (19) of the passage proof. In particular \(C<0\)
by (9) there and the positive transport factor. The errors tend
to zero also after applying \(v\partial_v\), \((v\partial_v)^2\)
or \(j\partial_j\), as \((v,j,K)\to0\). For the second derivative
use the same uniform complex extension and Cauchy estimates as
in section 4 of that proof, followed by differentiating the
inverse coordinate relations. More explicitly, at fixed \(K\)
set \(u=\epsilon\rho\), \(\epsilon=\sqrt{u^2+K/\omega^2}\).
Then \(j=c_j(z)u+\epsilon o(1)\) with
\(j_u=c_j(z)+o(1)>0\) uniformly and \(j_v=O(\epsilon)\).
The operator \(\epsilon\partial_u\) equals
\(\rho\epsilon\partial_\epsilon+(1-\rho^2)\partial_\rho\).
The change from a derivative in \(v\) at fixed \(u\) to one at
fixed \(j\) adds a bounded multiple of \(\epsilon\partial_u\)
with bounded first weighted derivatives. This proves the stated
error estimates. It also shows that the graph (4) is single-valued
over a whole fixed rectangle in \(v,j\) for sufficiently small
positive \(K\), by the uniform positive \(j_u\) and the full
range \(-1<\rho<1\).

At a boundary point on an arc where \(j\) stays small but bounded
away from 0 as \(K\to0\), \(\rho\to\operatorname{sign}j\) by the
same estimates. To be precise, choose the chart sufficiently
small so the sign is fixed near each of \(\rho=\pm1\). Then
\(|j|\le C_1\epsilon\) forces \(\epsilon\) bounded below there,
and (4) of the passage proof forces \(|\rho|\to1\).
The coordinates in (3)–(4) of that proof identify the two
possibilities:
\[
 \begin{array}{c|c|c}
 \text{half-line type}& j>0&j<0\\ \hline
 1&C&A\\
 2&C&B .
 \end{array} \tag{5}
\]
Indeed for both types the factor proportional to \(1-\rho\)
is \(g\), while the other small factor is \(D\) or \(p\),
respectively. At fixed nonzero \(j\) the other two factors are
bounded below, which gives the table directly in the jet sense.
The slope cannot degenerate in such a boundary limit because
degeneration requires two zero factors by (1).

Call an arc **switching** if its two boundary ends have opposite
signs of \(j\). These are exactly the arcs joining \(C\) to the
other alternative in (5). The local description is as follows.
All rectangles used below are fixed small closed rectangles
containing the origin in their interiors. Their sides can depend
on the chosen exterior. First choose the rectangle, then take
all sufficiently small \(K>0\).

### Nonvanishing \(j\) partial

If \(F_j(0)\ne0\), there is one arc, switching exactly when \(p_*\)
is odd. Indeed \(\mathcal H_j\to0\) by (19) of the passage proof,
so the equation is strictly monotone in \(j\). Choose the two
\(j\) sides first, then the two \(v\) sides sufficiently close
to zero to guarantee opposite residual signs on the \(j\) sides.
The arc is a graph in \(v\), transverse to its two boundary edges.
At the fixed \(v\) boundaries, the sign at \(j=0\) tends to that
of \(F(v,0,0,0)\), so the signs of the two endpoint \(j\) values
are opposite exactly for odd \(p_*\). These values stay bounded
away from zero as \(K\to0\).

### Vanishing \(j\) partial and nonvanishing \(v\) partial

If \(F_j(0)=0,\ F_v(0)\ne0\), the roles of the two variables give
one graph in \(j\), so one switching arc. Here \(p_*=1\).

### Both partials zero

Now \(F_h(0)\ne0\), so write the right hypersurface as
\(h=N(v,j,K)\) analytically. Put
\[
 P=p_*,\qquad d=\operatorname{ord}_{v=0}N_j(v,0,0),
 \qquad N(v,0,0)=A v^P+O(v^{P+1}) .
\]
Use \(d=\infty\) for the identically zero germ. Otherwise write
\(N_j(v,0,0)=B v^d+O(v^{d+1})\). Here \(P\ge2,\ d\ge1\).
The equation \(M=N-\mathcal H=0\) has the expansion
\[
 M=A v^P+B j v^d-C r^\beta+
   o\big(|v|^P+|j|\,|v|^d+r^\beta\big) . \tag{6}
\]
For \(d=\infty\) omit the mixed term everywhere. The same expansion
with differentiated leading terms and the same absolute error
bound holds after applying the Euler derivatives specified in (4).
This uses \(j^2+K=O(r^2)=o(r^\beta)\). In particular \(v=0\)
cannot occur for \(K>0\) in the small rectangle.

**Case \(d/P>1-1/\beta\).** The mixed term is negligible relative
to \(|v|^P+r^\beta\). For \(d<P\), split according to
\(|v|\le r^{\beta/P}\) or \(|v|>r^{\beta/P}\) to obtain this from
\(1+\beta d/P>\beta\). For \(d\ge P\) it follows directly.
There is one switching graph in \(j\) for each sign
\(\sigma=\pm1\) with \(\operatorname{sign}(A\sigma^P)=\operatorname{sign}C\),
and no other arc. Indeed on each admissible side
\[
 |v|=(|C/A|^{1/P}+o(1))r^{\beta/P},
\]
and the \(v\) derivative has fixed nonzero sign near that balance.
This follows from (6) and its differentiated estimate. Evaluating
on either side of the balance proves existence by continuity.
Choose the \(v\) sides first and then the \(j\) sides sufficiently
small so all roots stay away from the \(v\) sides.

**Case \(d/P<1-1/\beta\).** There is one arc on each side
\(\operatorname{sign}v=\sigma\), and it switches exactly when
\(\operatorname{sign}(A\sigma^P)=\operatorname{sign}C\).
The two cases exhaust the possibilities since \(\beta\) is
irrational. Here are details ruling out extra closed components.

Choose the \(v\) sides first, then take the \(j\) sides at
\(j=\pm\delta\) with \(\delta\) sufficiently small. There are
no zeros on the \(v\) sides for small \(K\). On the \(j\) sides
there are two boundary points in total for each sign of \(v\).
One is at the smaller scale and one at the larger scale
\[
 \begin{array}{ll}
 |v|\sim (|C|a^{\beta/2}/|B|)^{1/d}|j|^{(\beta-1)/d},
       &\operatorname{sign}(B j\sigma^d)=\operatorname{sign}C,\\
 |v|\sim |B/A|^{1/(P-d)}|j|^{1/(P-d)},
       &\operatorname{sign}(B j\sigma^d)=-\operatorname{sign}(A\sigma^P).
 \end{array} \tag{7}
\]
Here the asymptotics are for \(\delta\to0,\ K/\delta^2\to0\).
To verify them, at these boundaries \(r\sim\sqrt a\,|j|\).
For a root with \(|v|/|j|^{1/(P-d)}\) bounded below, domination
by the pure power excludes unbounded ratios. At a nonzero finite
ratio the \(r^\beta\) term is negligible since \(P/(P-d)<\beta\),
giving the second line. If the ratio tends to zero, the pure power
is negligible compared to the mixed term, giving the first line.
Each nonzero balance is a simple root in its rescaled variable.
The differentiated estimate in (6) gives uniqueness and
transversality, and evaluation to either side gives existence.
In particular the boundary counts hold for all sufficiently small
\(\delta\) and then all sufficiently small \(K>0\). This iterated
assertion also follows by contradiction along sequences
\(\delta\to0,\ K/\delta^2\to0\).

A critical point of the coordinate \(j\) along the curve has
\(M_v=0\). At such a point (6) and \(vM_v=0\) imply
\[
 A v^P=\left(-\frac{d}{P-d}+o(1)\right)C r^\beta,\qquad
 B j v^d=\left(\frac{P}{P-d}+o(1)\right)C r^\beta.
\]
The two leading terms are \(O(r^\beta)\) because the coefficient
matrix of the two equations is invertible, so the stated errors
follow. Thus \(|v|\) is comparable to \(r^{\beta/P}\) and
\(|j|\) to \(r^{\beta(1-d/P)}=o(r)\). A second application of
the differentiated estimates gives
\[
 j M_j=\left(\frac P{P-d}+o(1)\right)C r^\beta,\qquad
 v^2 M_{vv}=(-Pd+o(1))C r^\beta .
\]
In particular \(j\ne0\) there and \(M_j\ne0\). In local graph
coordinates \(j''(v)=-M_{vv}/M_j\) has the sign of \(j\).
A positive critical value can only be a strict minimum and a
negative one only a strict maximum. The estimates hold throughout
a sufficiently small neighborhood by their sequential derivation.
No circle is possible, since it would have a maximum and minimum
of \(j\). The smooth compact fiber with its transverse boundary
is therefore a union of arcs. The two boundary points per sign
in (7) give exactly one arc per sign, with the claimed switching
rule.

In every case there are at most two arcs. For an odd-multiplicity
exterior root exactly one switches. For an even-multiplicity root
there are zero or two switching arcs. The coefficients in the
test depend on the exterior, while \(\beta\) and the sign of \(C\)
are the same for both nonconstant choices of half-line. This proves
that the local numbers and switching rules agree for the two rows.

## 4. Parity and separation in the global graph

Fix \(m\ge0\). In the graph at order \(n=m+1\) on the positive
sign with the two affine attachments adjoined, use the first
axis and take \(K>0\) small. Use the disjoint rectangles of section
3 for the type-1 half-line profile at every exterior of order \(m\).
There are only finitely many by
[exterior finiteness](ADS_COMPONENTS.md#10-finite-possibilities-at-the-degenerate-end).
These charts can be taken disjoint since the limiting opposite
unit-slope jets distinguish the exteriors by uniqueness. By
(1) and the small-slope coverage in the passage proof all the
arcs in the charts are in this order and sign graph. Their
boundary points are ordinary points of valence two, with the
boundary transverse to the graph.

Every crossing of the first level in (3) is in the interiors
of these arcs for all sufficiently small positive \(K\).
Otherwise a sequence of missed crossings gives a limiting pair
with a type-1 half-line and exterior count \(m\) by sections 1–2.
In its chart \(v,j\to0\), a contradiction. Each complementary
piece of the graph therefore has a constant sign of
\(g-\sqrt{K/2}\). At the arc boundary points this sign is negative
in case \(C\) and positive in case \(A\) by (5) and (1) of the
passage proof. The two Kerr attachments have opposite signs.

Cut out the open interiors of the displayed arcs. On the side
\(g-\sqrt{K/2}<0\), the finite graph left over has just one
odd-valence vertex from the attachments, since all other original
vertices have even valence. The new boundary vertices all have
valence one. Thus their total on that side is odd. An arc with
both ends on that side contributes two, an arc with neither
contributes zero, and a switching arc contributes one. Hence the
number of switching arcs is odd. Section 3 proves the asserted
odd parity of odd-multiplicity exterior roots.

The same cuts can be made for the type-2 half-line at order
\(m+2\) and negative sign. Equation (5) then compares \(C\) with
\(B\), and the proof that every first-level crossing lies in
the charts is unchanged. In either graph, if exactly one arc
switches, it lies on every path between the affine attachments
because the complementary pieces have the stated constant signs.
More generally the component joining the two attachments contains
an odd number of switching arcs, while every other component
contains an even number. These restrictions do not exclude
components with no switching arcs.


## 5. Finite Taylor reduction at the constant half-line

For the row \(\alpha=0\) of (1), the passage estimate has instead
\(\beta=\sqrt5>2\). The same graph representation (4) holds,
now with this exponent and \(C\ne0\), and the same estimates
on weighted derivatives. At a nonzero \(F_j\) or \(F_v\) the
corresponding single-arc descriptions in section 3 apply without
change. For the other roots the \(O(j^2+K)\) terms can be larger
than \(r^\beta\), so the two-arc assertion is not used. The
following reduction gives their local topology from finitely
many coefficients by a real algebraic model.

Use the same \(N,P=p_*\) as in the case of both partials zero in
section 3, and let \(T\) be the Taylor polynomial of \(N\) of
total degree \(3P\). For every rational number \(\gamma\)
sufficiently close to \(\sqrt5\), use the model
\[
              T(v,j,K)= C(a j^2+bK)^{\gamma/2}. \tag{8}
\]
For a sufficiently small fixed rectangle and all sufficiently
small \(K>0\), (8) has the same fiber topology as the true equation,
including the distinguished boundary sides. The models are
semialgebraic with the indicated real coefficients. The required
closeness of \(\gamma\) can depend on the root. This gives a
reduction, not a uniform numerical cutoff on the Taylor orders
or denominators over all exteriors.

Here is the proof. First homotope \(N\) linearly to \(T\) and
\(\mathcal H\) linearly to \(C r^\beta\), then vary the exponent
continuously from \(\beta\) to \(\gamma\). Along a sequence of
zeros tending to the origin with exponents tending to \(\beta\)
we have \(|v|=O(r^{1/P})\), uniformly by the pure \(v^P\) leading
term. The Taylor remainders, including their Euler derivatives,
are \(o(r^\beta)\) since \((3P+1)/P>\beta\). In particular a
sequence of singular points in the \(v,j\) fibers would imply
\[
 |T|\asymp r^{\beta_i},\qquad
 vT_v/T\to0,\qquad jT_j/T-\beta a j^2/r^2\to0,\qquad
                      \beta_i\to\beta .
\]
The [analytic critical-point test](ADS_PASSAGE.md#an-analytic-critical-point-test)
still applies. Indeed the only use of the two-sided estimate in
its polynomial argument is \(r^{d_+}\le |T|\le r^{d_-}\) eventually
for every pair of rationals enclosing \(\beta\). Thus no such
sequence exists. This argument by contradiction supplies one
neighborhood and one open interval of exponents about \(\beta\)
working throughout the homotopy.

Choose the two \(v\) sides first, then the two \(j\) sides at
\(\pm\delta\) sufficiently close to zero, so the \(v\) sides
contain no zeros. The \(j\) sides may be chosen transverse for
the entire homotopy and sufficiently small positive \(K\). To
check this, suppose transversality fails for arbitrarily small
\(\delta\), with exponents tending to \(\beta\), and for each
such failure there are arbitrarily small \(K>0\). Pass to the
limit \(K=0\) at each fixed nonzero \(j=\pm\delta\). This is
legitimate since \(\epsilon\) is then bounded below in the chart,
and the analytic extension to \(\rho=\pm1\) gives convergence
including the \(v\) derivative. The resulting sequence satisfies
\[
 |T(v,j,0)|\asymp |j|^{\beta_i},\qquad vT_v(v,j,0)/T(v,j,0)\to0 .
\]
Take a subsequential limit of \(jT_j/T\), allowing infinity.
By semialgebraic curve selection applied to the ratios as in
the critical-point test, for arbitrarily close rational bounds
around \(\beta\) an arc exists with \(\operatorname{ord}j=1\)
in relative orders and the order of \(T\) between those bounds.
The logarithmic derivative identity forces this last order to
be the finite chosen limit of \(jT_j/T\), independent of the
bounds. This contradicts the irrationality of \(\beta\).
This proves the transverse cut assertion, shrinking the allowed
exponent interval if needed.

At a fixed sufficiently small \(K>0\), the two compact homotopies
are therefore by smooth curves transverse to the same boundary
sides. Lifting the homotopy parameter by a smooth tangent vector
field preserving the boundary, as in the last section of the
passage proof, identifies the fibers with those of (8).

There are at most \(P\) boundary points per \(j\) side and their
number on each side is congruent to \(P\) modulo two. In fact the
\(P\)-th \(v\) derivative in the model stays nonzero, and the
signs on the opposite \(v\) sides differ exactly for odd \(P\).
Rolle's theorem and transversality prove both claims. The
switching arcs in this case join alternatives \(A,B\) in (2),
since for the constant type the factor proportional to
\(1-\rho\) is \(p\) and that proportional to \(1+\rho\) is \(D\).
Each switching arc contributes one boundary point to each side,
each returning arc contributes two to one side, and any circle
contributes none. Thus the parity of the switching count is again
the parity of \(p_*\).

In particular, **each odd-multiplicity exterior root is attained
with every one of the three half-line types** in (1). Indeed each
row then has a switching arc for all sufficiently small positive
\(K\), with opposite signs of \(j\) at its ends. Points with
\(j=0\) on such arcs converge to the reference root by isolation
and (4) as \(K\to0\). This conclusion does not identify the
global components carrying those three arcs.
