# Component restrictions as the angular constant tends to zero

Here \((G,P,Q,K)\) denotes a normalized AdS profile of fixed order \(n\) as in
[the topology results](BRANCH_TOPOLOGY.md), with its two axes ordered. One
can include the affine resonances. The two inward slopes of \(Q\) in the
normalized interval are \(k_-,k_+>0\). All the results below are statements
about limits of the scalar boundary problem. They make no claim that the
singular limit itself is a regular horizon.

* **No interior pinching.** As \(K\downarrow0\), subsequential limits have
  \(Q,G>0\) on the whole open interval. The smaller inward slope may tend
  to zero, but the larger one has a positive lower bound at fixed order.
* **Finiteness with comparable slopes or warp values.** Fix any
  \(0<\eta\le1\) and impose \(\min(k_-,k_+)\ge\eta\max(k_-,k_+)\)
  or the same condition on \(G(-1),G(1)\). The whole order-\(n\) family for
  \(0<K<32/729\) then has finitely many components and finitely many changes
  of fiber topology. This includes the even profiles without any lower
  cutoff on \(K\). In particular their number at fixed order is uniformly
  bounded in \(K\) and constant for all sufficiently small positive \(K\).
* **Two exceptional limits.** If \(P/G\) tends to zero in the interior, the
  limit is one of exactly two profiles up to reflection. The asymmetric
  one has order zero and the symmetric one has order one. Both occur.
  Near each, the positive solutions form exactly one sector of a smooth
  analytic surface. The angular constant has a nondegenerate saddle on
  the extended surface. Both sectors belong to components whose closures
  meet the affine family. At order one with \(W(-1)<0\), the even
  profile is unique for all sufficiently small \(K>0\).
* **All other limits.** In the interior \(P/G>0\) and \(K/(GP^2)\to0\).
  At one simple end both \(G,P\) vanish to first order. If the other end
  degenerates, it has the single asymptotic state described below.
  This degeneration must occur on the known links between resonances
  at every order \(n\ge2\), and on the positive side at order one.
  For every nonnegative count of interior zeros of \(G'''/G\) there
  are finitely many such normalized limiting profiles, at least one.
  Rescaling to unit inward slope at a degenerating axis gives only
  three possibilities for the limiting pair \(G,Q\) on the half-line.

Thus at fixed order any infinite sequence of **distinct components** of
the full positive-\(K\) family must have both slope ratios and endpoint
warp ratios tending to zero (smaller divided by larger), and can
accumulate only at the finitely many one-sided degenerations. In
particular only finitely many components can
contain even profiles. This does not prove that every component meets
the affine family in its closure.

## 1. The interior and simple ends

Use [the scalar equations](SOLUTION.md#the-equations-and-conventions)
and [the logarithmic system](MATCHING.md), with
\[
 R=Q',\quad F=\log G,\quad B=\log P,\quad L=P/G,\quad J=K/(GP^2),
 \qquad a=QF',\quad d=Q(F'+B').
\]
Then
\[
 R'=6G-2,\quad a'=2G-2+L,\quad d'=4G-2+J,\quad
 R(a+d)-a^2+ad-d^2=Q(6G+L+J-4). \tag{1}
\]
The functions \(G,L,J\) are positive, \(G<1\), and \(L,J\) have uniformly
bounded integrals. The mode \(w\) has \(n\) interior zeros and satisfies
\[
 (Q^4w')'=(6-28G)Q^3w. \tag{2}
\]
For a non-affine member it is a multiple of \(W=G'''/G\). Also write
\(Y=G''\), so that
\[
 Y'=GW,\qquad (Q^3W)'=-10Q^2Y. \tag{3}
\]

Consider any sequence with \(K\to0\). Pass to a subsequence with
\(Q_j\to Q\ge0\) in \(C^1\) using the bound on \(Q_j''\). The limit cannot
vanish on any open interval. Indeed the argument excluding the
[identically zero limit](CONTINUATION.md#what-must-degenerate-as-k-tends-to-zero)
is local. On such an interval \(G_j\to1/3\) in distributions, and on a
smaller interval the bounded number of zeros of \(G_j''\) yields local
uniform convergence by convexity or concavity. The affine case is
immediate. Taylor's bound there gives \((Q_j')^2/Q_j\to0\) locally
uniformly. In \(ds=dx/\sqrt{Q_j}\) the interval grows arbitrarily long,
whereas the potential of \(Q_j^{7/4}w_j\) tends locally uniformly in \(x\)
to \(10/3>0\), contradicting the fixed count by Sturm comparison.

On any component \(I=(l,h)\) of \(Q>0\), we have smooth local subsequential
limits of \(G,L,J,f=F_s,b=B_s,r=R/\sqrt Q\). This uses only the local
energy bound and polynomial evolution in
[the same argument](CONTINUATION.md#what-must-degenerate-as-k-tends-to-zero),
independently of the axis values. Both \(a=\sqrt Q f\) and
\(d=\sqrt Q(f+b)\) tend to zero at any degenerate end \(Q=R=0\) by
the completed square in (1). Each of \(G,L,J\) is either positive or
identically zero on \(I\) by its multiplicative evolution. Both \(L,J\)
are integrable by Fatou. Here and below use one diagonal subsequence
on the countably many components.

If \(G\equiv0\) then \(Q''=-2\) on \(I\), so both ends are simple. Every
simple end is an original axis since \(Q\) is nonnegative and differentiable.
For a limit with both ends simple, normalize \(w_j\) to have sup norm one.
The integrated equation (2) bounds \(w_j'\) uniformly, since near either
end \(Q_j\) is uniformly comparable to the inward displacement. A nonzero
uniform limit solves (2) in the interior with bounded derivative. For
\(G=0\), multiplication by \(w\) and integration would give
\(-\int Q^4(w')^2=6\int Q^3w^2\), impossible. So \(G>0\) on \(I\).

At each simple end the convergence of \(G_j,Q_j,W_j\) extends smoothly
to that axis, using \(W_j=0\) for affine profiles. To see this, normalize
a nonzero \(W_j\) to value one there. On a short fixed end interval
(2) bounds its derivative by a uniform constant times its sup norm.
Hence the normalized function stays between \(1/2\) and \(3/2\) after
shrinking. The original \(W_j\) is bounded at a fixed interior point
by smooth convergence and positivity of \(G\), so it is bounded on
this end interval as well. Now \(G_j'''=G_jW_j\) and interior convergence
give uniform bounds down to the end for the first three derivatives
of \(G_j\). Equations (1)–(3) bootstrap this to smooth convergence. For
example, with inward distance \(y\) and \(H=Q/y\), (3) reads
\[
 W(y)=-10H(y)^{-3}\int_0^1 t^2 H(ty)^2Y(ty)\,dt \tag{4}
\]
in inward coordinates. This formula gains regularity from \(Y'=GW\).

In particular \(G\) has vanishing order \(\alpha\in\{0,1,2\}\) at a
simple end. Vanishing of all three initial jets would give \(G=0\)
by ordinary uniqueness in \(G'''=WG\). Here order zero means nonzero
value. In the original orientation \(a/R\to\alpha\). Also
\[
 P=G(2-2G)+(QG')'-Q(G')^2/G \tag{5}
\]
extends smoothly there, even for \(\alpha>0\). The local analytic
jet construction in section 3 proves analyticity of these limiting
functions.

## 2. The possible limits

By \(G^3L^2J=0\) on \(I\), either \(L=0\) or \(L>0,\ J=0\).

### When \(L=0\)

After a translation of \(x\), (1) gives
\[
 a=(R-4x)/3,\qquad
 C=R^2-2Rx-2x^2-\tfrac32 Q(6G-4)=\text{constant}. \tag{6}
\]
The second identity follows by differentiation. At a degenerate end
\(a=R=0\), hence \(x=0\). At a simple end,
\[
 x=(1-3\alpha)R/4,\qquad
 C=\tfrac38 R^2(1+6\alpha-3\alpha^2)>0.
\]
There cannot be two degenerate ends, nor both a degenerate end and
a simple one since the former gives \(C=0\). Both ends are simple.
Write \(T=h-l\) and denote the two inward slopes by \(k_l,k_h\).
Then \(k_l+k_h=2T-6\int_I G<2T\). The endpoint positions show that
at least one exponent must be 2. The other cannot be zero, as
equality of \(C\) would give \(k_l=k_h=T\). Up to reversing the interval,
the possibilities are
\[
 \begin{array}{c|c|c}
 (\alpha_l,\alpha_h)&(k_l/T,k_h/T)&T^{-1}\int_I G\\ \hline
 (2,1)&(2/3,1/3)&1/6\\
 (2,2)&(2/5,2/5)&1/5 .
 \end{array} \tag{7}
\]
Existence, uniqueness and order are addressed below.

### When \(L>0,\ J=0\)

After a translation of \(x\), (1) gives
\[
 d=(2R-2x)/3 . \tag{8}
\]
At a simple end let \(\beta\) be the order of \(P\) from (5). Integrability
of \(L\) gives \(\beta\ge\alpha\). Hence \(QL\to0\), and (1) becomes
\(\alpha^2+\alpha\beta+\beta^2=2\alpha+\beta\).
At a degenerate end \(d=R=0\), so \(x=0\). The complete list of necessary
endpoint conditions in this case is
\[
 \begin{array}{c|c}
 (\alpha,\beta)&x\\ \hline
 (0,0)&R\\
 (0,1)&-R/2\\
 (1,1)&-2R\\
 \text{degenerate}&0 .
 \end{array} \tag{9}
\]
Without an end of type \((1,1)\), this would give
\(T\le(k_l+k_h)/2<T\), where a degenerate slope is counted as zero.
In particular every positive component has an original axis as one
of its ends.

At a degenerate end, orient inward and let \(y\) denote distance from
it. The limit \(m=\lim_{y\downarrow0}G(y)\) exists since each \(G_j\)
has bounded variation uniformly at fixed order, by the bound on the
number of its critical points. Consequently
\(Q=(3m-1)y^2+o(y^2)\) and \(Q_y=(6m-2)y+o(y)\). If \(m=1/3\),
the energy bound gives \(|d|=O(|R|+\sqrt Q)=o(y)\), contradicting (8).
Thus \(m>1/3\) and the end has infinite \(s\)-length. All state variables
\((G,L,J,f,b,r)\) are bounded there by (1), with bounded derivatives
of every order in \(s\). Taking translated limits towards that end
gives a whole-line trajectory with \(G=m\) constant, \(f=0\) and
\(L=2-2m\) by (1). If \(m<1\) then \(L>0\), so \(b=0\) and the second
log equation gives \(m=1/2\). Here \(r^2=2\) and
\[
 w_{ss}+\tfrac72 r w_s+(28m-6)w=0
\]
has negative discriminant. As in
[the middle-length argument](COMPACTNESS.md#2-the-middle-interval-has-bounded-length),
translate a diagonal subsequence of the original profiles and normalize
the modes to unit Cauchy data norm at the translated origins. The
limiting constant equation has more than \(n\) simple zeros on a
sufficiently long finite interval, impossible. Hence the inward limit
is
\[
 G\to1,\quad Q/y^2\to2,\quad L,J,f\to0,\quad
 r\to2\sqrt2,\qquad b\to\sqrt2, \tag{10}
\]
where the last equality follows from (8).

There are at most two positive components of \(Q\) by the preceding
axis requirement. The zero set has empty interior, so if there were
two they would meet at one degenerate interior point. In the original
orientation, the limit of \(2f+b\) would be negative on its left side
near that point, positive on the right. This is impossible since
\[
 \big((GP^2)^{1/3}(2F+B)'\big)'=
 -\tfrac13(GP^2)^{1/3}(B'-F')^2\le0
\]
on every approximating profile. It suffices to compare two fixed
interior points on opposite sides using smooth local convergence.
Thus \(Q,G\) are positive throughout the open interval. In the one
degenerate case the opposite slope is \(T/2\) by (9), and the mean
of \(G\) is \(1/4\). These conclusions also prove the claimed positive
lower bound for the larger slope, using compactness away from \(K=0\).

## 3. Finite topology all the way to zero with comparable slopes

There is a useful analytic coordinate system even when standard
positive log coordinates break down. In inward distance from a simple
axis take the four jets
\[
 (k,g,u,v)=(Q_y(0),G(0),G_y(0),G_{yy}(0)),\qquad k>0 .
\]
They determine a unique analytic regular solution of (3) and
\(Q''=6G-2\), with no positivity condition on \(G\) or \(P\). Indeed, given
\(Y\) near \(v\) in the sup norm on a small complex disk, form
\[
 G(y)=g+uy+\int_0^y(y-z)Y(z)\,dz,\qquad
 Q(y)=ky+\int_0^y(y-z)(6G(z)-2)\,dz .
\]
Compute \(W\) by (4) and replace \(Y\) by \(v+\int_0^yGW\,dz\).
For jets in a small complex neighborhood and disks sufficiently small,
\(Q/y\) stays uniformly away from zero. All operations before the last
integral are uniformly bounded and Lipschitz on a fixed bounded ball
of inputs. The last integral contributes a factor of the disk radius.
The map thus preserves a closed ball about the reference constant \(v\)
and contracts there after shrinking the parameter neighborhood.
Iteration gives joint analyticity and the identical real-segment
argument gives uniqueness among smooth germs. The normalized regular
mode at either axis is analytic in these jets as well, by the integral
equation of (2) with \(w(0)=1\) and the same contraction argument.

On any fixed comparable-slope family the preceding compactness at
zero, together with [compactness for positive strips](COMPACTNESS.md),
gives compact closure of the eight jets and of \(G,Q,W\) in the smooth
topology. Both end slopes are bounded away from zero and \(Q/(1-x^2)\)
has a positive lower bound throughout. Each limit is represented by
two regular jet solutions continued to the midpoint. In a neighborhood
of its jets, matching consists of six analytic equalities
\[
 (Q,R,G,G',Y,W)_{\rm left}=(Q,R,G,G',Y,W)_{\rm right} \tag{11}
\]
using the same orientation. Ordinary analytic dependence suffices
between each short germ and the midpoint. The count condition is
analytic matching of the two normalized modes up to a nonzero
multiplier, together with the specified number of zeros on the
two half intervals, counting any midpoint zero just once. The
multiplier can be eliminated by vanishing of the determinant of
their two nonzero Cauchy vectors.

Take finitely many small closed boxes in the jet data covering the
compact closure, each within one such neighborhood. The continued
solutions on each half interval, including the ends, are definable
there by restricted analyticity, subdividing into finitely many
smaller boxes if needed. Counting \(n\) zeros is a finite first-order
condition for a fixed integer \(n\). The positivity tests \(G>0\),
\(P>0\), \(Q>0\) in the appropriate intervals use (5) only where \(G>0\).
The angular constant can be read at the midpoint. The resulting
conditions together with (11) and the mode test are necessary and
sufficient for the positive profiles. The coordinate map is a
homeomorphism onto the jet set by germ uniqueness and continuous
dependence, including the reconstruction of \(P\) near every regular
profile. Reflection exchanges the end jets, so also its fixed set
and quotient are definable.

The [definable finiteness and triviality arguments](BRANCH_TOPOLOGY.md#finitely-many-changes-away-from-zero)
now apply to the **whole positive interval** for this family. This
also works after removing the affine points or fixing the sign of
\(W\) at one axis. Each fixed-\(K\) even fiber is finite by
[the center oval argument](BRANCH_TOPOLOGY.md#finiteness-of-the-even-profiles).
Even profiles have equal inward slopes, proving the even assertions.
Each component in a slope-restricted family lies in one unrestricted
component. Thus only finitely many unrestricted components meet each
such family. The strip result away from \(K=0\) likewise applies to
unrestricted components. These facts imply the restriction on any
sequence of distinct components in the introduction.

## 4. The two exceptional profiles

Here we construct and classify the solutions with \(L=0\) in (7) before
proving that positive solutions approach both of them.

### Uniqueness and order

Rescale to \(k_l=1\). In (7) the translated left end is
\(l=-5/4\), and the right end is \(h=1/4\) or \(h=5/4\),
respectively. The constant \(C=3/8\) is fixed. We have
\(a(l)=2\), and \(a(h)=-1/2\) or \(-2\). Since \(a'=2G-2\),
the maximum of \(G\) occurs at \(a=0\). It is unique, since an
interval with \(a=0\) would force \(G=1\) and hence the constant
solution by interior uniqueness. The bound \(a'>-2\) gives
\[
 -1/4=l+1<x_{\max}<h+a(h)/2\le1/4.
\]
At that maximum \(R=4x\). Thus
\(C=6x_{\max}^2-\tfrac32Q(6G-4)\) gives \(G_{\max}<2/3\).
Equation (6) reads
\[
 QQ''=\tfrac23(R^2-2Rx-2x^2-C)+2Q . \tag{12}
\]
For two solutions of the same type, \(u=Q_1-Q_2\) therefore solves
\[
 Q_1 u''-\tfrac23(R_1+R_2-2x)u'+(6G_2-4)u=0
\]
with zero end values. The maximum principle gives \(u=0\).
In type \((2,2)\) this also proves evenness by reflection.

In the interior direct differentiation gives
\[
 QY'+(2R-a)Y=-2G' . \tag{13}
\]
At a zero of \(Y=G''\), its derivative is strictly negative
on the rising part of \(G\), strictly positive on the falling part.
At the maximum \(Y<0\) by \(a'=2G-2<0\).
An end of exponent 2 has \(Y>0\). At an end of exponent 1 use
inward distance \(y\), so \(Q=ky-y^2+O(y^3)\) and
\(QF_y=k-2y+O(y^2)\). Thus
\(F_y=1/y-1/k+O(y)\) and \(Y=-2G_y(0)/k<0\) there.
Consequently \(Y\) has one zero for type \((2,1)\), two for
\((2,2)\). Between consecutive zeros of \(Y\) there is exactly
one zero of \(W\) by the strict monotonicity of \(Q^3W\) in (3)
and Rolle's theorem. On the two outer parts there is none because
\(Q^3W=0\) at the ends. This gives orders zero and one. The initial
\(W\) is negative in both orientations displayed in (7).

### Existence by shooting

Use \(y=x+5/4\), \(Q_y(0)=1\) and start with
\(G(y)=c y^2(1+O(y))\), \(c>0\). The equations are
\[
 Q=y-y^2+6\int_0^y(y-z)G(z)\,dz,\qquad
 QF_y=2-2y+2\int_0^yG(z)\,dz .
\]
Writing \(G=y^2 H\) gives
\[
 Q(\log H)_y=\int_0^y(12z/y-10)G(z)\,dz . \tag{14}
\]
These integral equations have a unique analytic germ with \(H(0)=c\).
Indeed substitute \(G=y^2H\) in the integrals and take
\(H=c\exp\big(\int_0^y(\log H)_z\,dz\big)\) as the iteration,
with the derivative on the right evaluated by (14). The integrand
is \(O(y^2)\), Lipschitz with constant \(O(|y|^2)\) on a fixed ball
of bounded holomorphic inputs since \(Q/y\) stays away from zero.
This is a contraction on a small disk, locally uniform in \(c\).
Equation (6) holds with \(C=3/8\) by the initial data.

While \(Q>0\), \(H\) decreases. Initially this follows from
\(\int_0^1(12t-10)t^2\,dt=-1/3\). At a first stationary point,
\(H(ty)\) is nonincreasing in \(t\), so the right side of (14) is
at most \(-y^3 H(5y/6)/3<0\), a contradiction.
In particular \(G\le cy^2\). For all sufficiently small \(c\)
we have \(G<1/6\) while \(0<y\le2\), whence \(Q''\le-1\) and
\(Q\) reaches zero by \(y=2\). For sufficiently large \(c\),
\(G\) hits 1 before \(Q\) vanishes. Indeed while \(G\le1\) and
\(0<y<1/2\), (14) and \(Q\ge y-y^2\) bound
\(|(\log H)_y|\) by a universal constant. Hence \(G\ge cy^2 e^{-O(y)}\)
there, giving the assertion.

Consider the set of \(c\) for which \(Q\) reaches zero at finite
distance \(T\) with \(G<1\) throughout the intervening interval.
At such a zero \(T>1\) by the integral for \(Q\). The terminal
derivative exists since \(Q''\) is bounded. Writing \(h=T-5/4\),
(6) gives
\[
 R_h=h-\sqrt{3h^2+3/8}<0,\qquad
 a_h=(R_h-4h)/3<0
\]
since \(h>-1/4\). It follows that \(G\to0\) there. This set of \(c\)
is open and \(T\) continuous there. Indeed just before the terminal
zero, \(R,a\) are bounded above by strictly negative constants and
\(Q\) is arbitrarily small. These facts persist under small changes
of data. With \(G<1\), \(a\) is decreasing so \(G\) remains decreasing,
and \(Q''\le4\) ensures crossing within a distance \(O(Q)\) with
negative derivative.

On the component containing all small positive \(c\), \(T\to1\) as
\(c\downarrow0\) by \(G\le cy^2\) and the integral for \(Q\).
The component has a finite upper endpoint by the large-\(c\) test.
The values of \(T\) are unbounded as this upper endpoint is
approached. Otherwise take a bounded subsequence with limiting
distance \(T_0\). On every strictly shorter interval \(Q,R\) have
uniformly convergent subsequences, with \(Q\ge0\) in the limit and
\(Q(T_0)=0\) by the derivative bound. A zero at a positive interior
distance would have \(R=0\), contrary to (6) with \(C>0\). Thus
ordinary dependence gives the limiting solution up to \(T_0\),
since \(G\le1\) and \(a=(R-4x)/3\). An interior attainment of 1
would have \(a=0\) and force \(G\equiv1\), impossible. This puts
the upper endpoint back in the open set, a contradiction.

In particular \(T\) takes both values \(3/2\) and \(5/2\). For them
\(a_h/R_h=1\) and 2, respectively. The corresponding right germs
are regular. With inward distance \(z\) from that end,
\((\log G)_z=\alpha_h/z+O(1)\) gives
\(G=z^{\alpha_h}H_1\) with \(H_1\) continuous and strictly positive
at zero. The integrated equations for \(Q,QF_z\) then give one
additional derivative of \(H_1\) at each step. Explicitly,
\[
 Q=k_h z-z^2+6\int_0^z(z-t)G(t)\,dt,\qquad
 Q(\log H_1)_z=(\alpha_h-2)z+2\int_0^zG(t)\,dt
 -\frac{6\alpha_h}{z}\int_0^z(z-t)G(t)\,dt .
\]
After division by \(z\) every integral here uses a smooth fixed
kernel on \([0,1]\). Thus \(G\) is smooth. Differentiating the
\(L=0\) equations gives (3) in the interior, also following by
differentiating (13). Since \(G\) has order at most 2,
\(Q^3 G'''/G\) tends to zero at both ends. Formula (4) now gives
regular \(W\) at both, completing the construction.

## 5. Local attachment at both exceptional profiles

We verify that these limiting solutions are reached by positive
profiles and give the local topology of the entire matching problem
there. The [exact algebra check](verify_ads_components.py) verifies
the identities used here directly from the scalar jet equations.

On a fixed interior interval write \(\dot h=Qh'\) and introduce
\[
 Z=P\sqrt{G/Q},\qquad
 V=\frac{R^2+6Ra-3a^2}{4}-Q(6G+L-4).
\]
Every solution of the jet equations with \(G,Q>0\) satisfies
\[
 \ddot Z=(V-QL/2)Z,\qquad K=VZ^2-\dot Z^2 . \tag{15}
\]
These are identities even at zeros of \(P\). One way to see them
is to expand (5) and
\[
 K=G\{P(QP')'-Q(P')^2\}-2G^2P^2+P^3
\]
using \(Y'=GW,\ QW'=-3RW-10Y,\ R'=6G-2\).
When \(L=0\), (6) gives \(V=2C/3=\omega^2>0\).

Linearize (11) at either constructed profile, keeping the interval
fixed. An element of the kernel gives two variations with identical
linear Cauchy data at the midpoint, hence a variation satisfying
the linearized equations on the full interval and smooth at both
ends. In a coordinate \(dt=dx/Q\) for the unperturbed solution,
with \(t=0\) at the midpoint, (15) gives
\[
 \delta Z=A e^{\omega t}+B e^{-\omega t} . \tag{16}
\]
No change of the independent variable is needed in the variations
since \(Z\) vanishes identically at the reference profile.

The map of this kernel into the two coefficients in (16) is
injective. Indeed \(\delta Z=0\) implies \(\delta P=\delta L=0\)
on the open interval. Hence \(\delta a=\delta R/3+\text{constant}\)
by (1) or (5). Write the perturbed translation in (6) as
\(x-\xi\), so this constant is \(4\delta\xi/3\). At each end
\[
 \delta a=\delta Q\,G'/G+Q(\delta G/G)' .
\]
The first term is bounded since \(\delta Q\) vanishes there. A pole
of \(\delta G/G\) would give a pole of the second term, impossible.
Thus \(\delta G\) vanishes at least to the reference order, and
\(\delta a=\alpha\,\delta R\) at the end. In particular the endpoint
relations
\[
 x_i-\xi=(1-3\alpha_i)R_i/4,\qquad
 C=\tfrac38R_i^2(1+6\alpha_i-3\alpha_i^2)
\]
hold to first order. Here \(\delta C\) is constant by the linearized
interior equations, just as for (6). The two slopes therefore have
equal relative variation. The fixed distance between the endpoints
forces this variation to be zero by subtraction of the position
relations. Hence \(\delta\xi=\delta C=0\). Linearizing (12) gives
\[
 Q(\delta Q)''-\tfrac43(R-x)(\delta Q)'+(6G-4)\delta Q=0 .
\]
Since \(G<2/3\), the zero boundary values imply \(\delta Q=0\)
by the maximum principle. Then \(\delta G=0\), and all eight jet
variations vanish.

The differential of (11) is from eight variables to six. Its kernel
has dimension exactly two by injectivity and rank-nullity. The
implicit function theorem gives a smooth analytic two-dimensional
matching surface. The midpoint pair
\[
 X=Z,\qquad Y_0=\dot Z
\]
is a local analytic coordinate system by (16). On this surface,
\(K=VX^2-Y_0^2\) exactly, with \(V>0\) at the midpoint. Using
\((\sqrt V X,Y_0)\) instead gives an exact nondegenerate saddle,
equivalently the quadratic term \(4\omega^2 AB\) in the coordinates
of (16).

The regular positive profiles are exactly the sector
\[
 \sqrt V X>|Y_0| . \tag{17}
\]
Necessity is immediate. Conversely \(Q\) stays positive between
simple ends near these data. On the component of \(G>0\) containing
the midpoint, \(P\) is positive since it starts positive and a
zero gives \(K=-GQ(P')^2\le0\). A first interior zero of \(G\)
would have order 1 or 2 by \(G'''=WG\). Approaching it from
the positive side, (5) gives \(P<0\) near that zero. Indeed if the
inward distance from the zero is \(z\) and \(G\sim c z^\alpha\),
the leading term is \(-\alpha c Q(0) z^{\alpha-2}\) with \(Q(0)\)
here denoting the value at the zero. Thus \(G>0\) throughout
the interior. If \(G\) were zero at an axis, (5) would extend
smoothly there and the polynomial expression for \(K\) would give
zero. Now \(G>0\) up to both axes and \(P\) cannot vanish there
either. All required positivity follows.

For a small disk in these new coordinates, every sufficiently small
\(K>0\) cuts (17) in one connected arc. The order and the sign of
\(W\) at the first axis persist by simplicity of the zeros and
nonvanishing at the endpoints. This proves occurrence and local
uniqueness of the two exceptional limits.


## 6. Which components contain these two sectors?

Both sectors just constructed belong to the components attached to
the affine family. In the order-zero case there is a single separating
profile at each sufficiently small positive \(K\). In the order-one
case there is a unique even profile on its sign side at those \(K\).

At an axis in the normalized interval let
\[
 g=G(0),\quad p=kG_y(0)+2g(1-g),\quad
 D=k^2G_{yy}(0)+2(1-g)(p-g) \tag{18}
\]
in inward distance \(y\) from the axis. On regular profiles
\[
 K=2gpD,\qquad p=P(0)>0 . \tag{19}
\]
This follows by substitution in (5) and the formula for \(K\).
At a limiting jet with \(g=0\), \(p\) always means (18), as the
endpoint value of the reconstructed limiting \(P\) can be different.
For simple ends in (9) there is a dichotomy.

* In types \((0,0),(0,1)\), \(g\) stays bounded below.
* In type \((1,1)\), \(g/K\) tends to a finite positive constant.
  Indeed writing \(G=cy+e y^2+O(y^3)\), \(c>0\), one has
  \(p=kc\), \(L(0)=1+ke/c>0\) and \(D=2pL(0)>0\) at the limiting jet.

For any order \(n\), sign of \(W(-1)\), and choice of one axis,
every path on that sign joining the two fixed-\(K\) resonances for
small \(K>0\) must therefore cross the level
\[
                         g=\sqrt{K/2}. \tag{20}
\]
Indeed the [two resonances](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
tend to opposite affine profiles with simple ends, one vanishing
warp value and one positive warp value. Simplicity follows from
\(t_n<1\) in [the spectral description](BIFURCATION.md). Neither
limit can be of type (7), so (9) gives the claimed straddling.
The paths in question exist by the fixed-\(K\) graph theorem.

### Order zero

Use the orientation \(W(-1)<0\). Then \(G''\) is decreasing. The
right end cannot degenerate in any sequence of this sign and order.
Otherwise \(G'\) is bounded above near that end by monotonicity
of \(G''\) and bounded data at an interior point. By (10),
\(H=-\log G\) in the limiting inward coordinate would satisfy
\(0\le H(y)=O(y)\). But \(QH_y\to0\) and
\((QH_y)_y\le2(1-G)\le2H\). Set
\(S(y)=\sup_{0<t\le y}H(t)/t\). For small \(y\), \(0<t\le y\),
\[
 H_y(t)\le S(y)t^2/Q(t)\le(2/3)S(y)
\]
by (10). Integration gives \(S(y)=0\), impossible since \(G=1\)
on an interval would contradict \(L>0\) there.

Thus every sequence of crossings (20) at the **right end** as
\(K\to0\) converges to the asymmetric profile in (7). Indeed
neither alternative of the simple-end dichotomy applies. The order
and sign select \((2,1)\) in that orientation. To see preservation
of order here, the limiting \(W\) is nonzero and satisfies (2)
with simple interior zeros and nonzero endpoint values, so smooth
convergence preserves the count and sign. The jet identity (19)
extends analytically over the whole local matching surface, since
it holds in the open sector (17). At the right end \(g=pD=0\)
at the exceptional point. The nondegenerate Hessian of \(K=2g(pD)\)
implies that \((g,pD)\) are local analytic coordinates. Therefore
for every sufficiently small \(K>0\), (20) selects **exactly one**
order-zero profile of this sign. There is at least one by the path
argument and at most one by these coordinates and convergence.
It is a regular point of the fixed-\(K\) curve and separates the
two resonances on the sign graph. Hence the entire connected sector
(17) belongs to the component whose closure meets the affine family.
Reversal handles the other sign.

### Order one, negative sign

Consider even profiles with \(W(-1)<0\) at order one. No end can
degenerate by symmetry and section 2. Suppose a sequence with
\(K\to0\) has a limit of type (9). Both ends must then be of type
\((1,1)\), so the mean of \(G\) is \(1/4\) by their positions. The
limit cannot be affine. Order and sign thus persist as above.
The only zero of \(W\) is at zero by odd symmetry, and \(Y=G''\)
is positive near both ends and negative at zero. Indeed (3) gives
\(Y(0)=-Q(0)W'(0)/10<0\), and the sign of \(Y'=GW\) gives exactly
one change from negative to positive on \((0,1)\). At the center
the energy and the first log equation give
\[
 L(0)=4-6G(0),\qquad Q(0)Y(0)/G(0)=2-4G(0).
\]
Hence \(G(0)>1/2\). On \([0,1]\) let \(H=G-(1-x)/2\).
Then \(H(0)>0,\ H'(0)>0,\ H(1)=0,\ \int_0^1H=0\), and \(H''\)
changes from negative to positive just once. It follows that \(H\)
has exactly one interior sign change, from positive to negative.
Indeed \(H'\) first decreases and then increases, and the zero
integral requires a negative value of \(H\). Consequently
\(\int_0^1(1-x)H(x)\,dx>0\). But then
\[
 Q(0)=1-6\int_0^1(1-x)G(x)\,dx<0 ,
\]
a contradiction.

The only possible limit is therefore the symmetric profile in (7).
In the local coordinates (15)–(17), reflection sends
\((X,Y_0)\) to \((X,-Y_0)\), and \(V\) at the midpoint is invariant.
So \(Y_0=0\) selects precisely one even point of the positive sector
for each small positive \(K\). By compactness and the preceding
exclusion it is the unique even profile of this order and sign at
such \(K\). The component joining the two affine attachments contains
an even point by the [reflection argument](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
applied to that component, which is invariant since its two
attachments are exchanged. Thus this entire sector also belongs
to the affine-attached component.

### Higher orders force asymmetric degeneration

For \(n\ge2\) on either sign, or \(n=1\) with \(W(-1)>0\), a crossing
(20) at a specified axis must have the inward slope there tending to
zero as \(K\to0\). Otherwise passage to a simple-end limit would
contradict the dichotomy, since (7) is excluded by order and sign.
In particular the one-sided degeneration (10) actually occurs, and
every family of fixed-sign links between the two affine points
contains profiles with slope tending to zero at **each** prescribed
axis. The two choices give different profiles for small \(K\) since
the larger slope is bounded away from zero.

## 7. The end rescaling and a second finiteness theorem

Suppose the left slope \(k_j\to0\), reflecting if necessary, and
write the original left end as \(x=0\) by translation. Rescale the
inward distance and \(Q\) by
\[
 y=x/\lambda_j,\qquad \widehat Q_j(y)=Q_j(\lambda_j y)/\lambda_j^2 .
\]
All other scalar functions are composed with \(\lambda_j y\).
Use either \(\lambda_j=k_j\) or any intermediate scale
\(k_j/\lambda_j\to0,\ \lambda_j\to0\). The equations keep the same
form. We claim that subsequential limits satisfy
\[
 \begin{array}{ll}
 \widehat Q>0,\quad G>0,\quad L=0 & (0<y<\infty),\\
 G\to1,\quad \widehat Q/y^2\to2 & (y\to\infty).
 \end{array} \tag{21}
\]

Here are the compactness details specific to this rescaling. The
initial derivative of \(\widehat Q_j\) tends to 1 or 0 and the second
derivative is bounded. On bounded intervals take local \(C^1\)
limits, with smooth convergence of the states on the positive
components as before. The same local mode argument excludes zero
intervals. On finite intervals the integrals of \(L,J\) remain
bounded by (1) and the energy bounds for \(a,d\) at the interval
endpoints. A bounded positive component with two degenerate ends is
impossible by (6) or (8). If its \(G\) vanished identically,
\(\widehat Q''=-2\) would force simple ends, impossible at a
positive finite zero of a nonnegative differentiable function.
Any positive finite zero would have a component starting there
or to its right. Each such component must be unbounded, and (10)
holds at its left end by the same proof. There must then be an
adjacent component on its left since zero intervals are excluded
and bounded components with two degenerate ends are impossible.
The sign argument for \(2f+b\) again excludes that situation. Thus
\(\widehat Q>0\) throughout \((0,\infty)\), and \(G>0\) since
\(\widehat Q''=-2\) on the whole half-line is impossible.

The limit \(m=\lim_{y\to\infty}G(y)\) exists by bounded variation
uniformly on all finite intervals, using the fixed count. Hence
\(\widehat Q/y^2\to3m-1\) and \(\widehat Q_y/y\to6m-2\).
The case \(m=1/3\) is impossible. On intervals \([Y,2Y]\) rescale
again by \(Y\to\infty\). The new \(Q\) and \(Q''\) tend uniformly to
zero, and the Taylor bound of section 1 makes \(r\to0\) uniformly on
the middle part. The oscillation contradiction applies there by
a diagonal choice of original intervals. Thus \(m>1/3\). As at the
degenerate end, translation in \(s\) forces \(m=1\) and \(f,L\to0\).
Indeed a constant state with \(1/3<m<1\) has \(L=2-2m>0\),
\(J=0\), \(b=0\), and hence \(m=1/2\), excluded by oscillation.
For \(m=1\), the limiting energy gives
\(2\sqrt2\, b-b^2=2+J\), forcing \(b\to\sqrt2,\ J\to0\).
Since \(L_s=(b-f)L\) and \(s\to\infty\), the limit \(L\to0\)
requires \(L\equiv0\). This proves (21).

For the intermediate scales \(a(0)=0\) by the energy bound at a
degenerate end. Hence \(a'=2G-2\le0\), so \(G\le1\) must be identically
1 to have the limit in (21). Thus every intermediate rescaling
converges to
\[
 G=1,\qquad \widehat Q=2y^2 . \tag{22}
\]
For \(\lambda_j=k_j\) there is instead smooth convergence of the
jets at the simple end by section 1. If \(G(0)>0\) in this rescaling,
the same argument gives \(G\equiv1\). Otherwise the order at that
end is 1 or 2. In all three cases \(pD=0\) at the limiting jet in
(18). For order 1 this follows from \(G_{yy}(0)=-2G_y(0)\) in
unit-slope coordinates, and for order 2 it follows from \(p=0\).
The quantities \(g,p,D\) are unchanged by the rescaling. Therefore
(19) proves
\[
  G_j(0)/K_j\longrightarrow\infty
      \quad\text{at a degenerating axis}. \tag{23}
\]
At the opposite axis the ratio has a finite strictly positive limit
along every convergent subsequence by type \((1,1)\).

In particular **any fixed lower bound on the ratio of the smaller
to the larger endpoint value of \(G\) also gives finite topology
over all positive \(K\)**, with finitely many changes of fiber type.
Such a bound forces comparable slopes by (23), and the added endpoint
inequality is definable in the jets of section 3. This applies, for
example, to the equal-endpoint profiles furnished by the fixed-\(K\)
path theorem, whether or not they are even.

## 8. The node count at a degenerating end

For sequences with \(k_j\to0\) and \(G_j(0)\to0\) at the left axis,
the unit-slope limit in section 7 has initial order 1 or 2.
Let \(m_0\) be the number of zeros of \(W\) in the open interval of
the unscaled limit of type (10). Then
\[
 \begin{array}{c|c|c}
 \text{sign of the original left }W&\text{unit-slope initial order}
             & n\\ \hline
 +&1&m_0+1\\
 -&2&m_0+2 .
 \end{array} \tag{24}
\]
In particular **every nonnegative integer occurs as the number of
interior zeros of a one-sided degenerate exterior limit**. Take
\(n=m_0+1\) and positive sign at the left and use (20) and section 6.

To prove (24), in the unit-slope half-line limit \(a'=2G-2\le0\)
and \(G\to1\) force \(a>0\) everywhere. Indeed once negative it
would make \(G\) decreasing, and attainment of 1 with zero derivative
would force the constant solution. Thus \(G\) increases to 1.
By (13) every zero of \(Y\) has negative derivative. For order 1,
\(Y\) starts negative and stays negative, hence \(W>0\) by (3).
For order 2, \(Y\) starts positive and must become negative since
a strictly increasing convex function cannot be bounded above on
a half-line. Now \(Q^3W\) first decreases then increases, and \(W\)
must become positive since an eventually negative nonincreasing
\(Y\) would force \(G'<0\). This gives exactly one zero of \(W\)
in the half-line for order 2. The starting signs persist on the
original profiles by smooth convergence in the unit-slope coordinates.

In the unscaled limit \(W\) has only finitely many interior zeros,
all simple, since it is not identically zero and any \(n+1\) simple
zeros would persist on the approximating profiles. It cannot be
identically zero because an affine \(G\) approaching 1 at the left
would give \(1-G=O(x)\), excluded by the estimate for \(H\) in
section 6. The sign of \(W\) near that end is negative. Otherwise
\(G''\) would be increasing, hence bounded above toward the left,
and \(G'\) bounded below. This again gives \(1-G=O(x)\).
The opposite simple end has nonzero \(W\) by (2) and endpoint
uniqueness.

Finally, between a sufficiently distant point in the unit-slope
limit and a sufficiently small positive position in the unscaled
interval, the mode has at most one zero. Indeed the
[Liouville potential](BRANCH_TOPOLOGY.md#a-quantitative-oscillation-bound)
\[
 \tfrac{35}{2}G-\tfrac52-\tfrac{35}{16}r^2
\]
is negative throughout \(A k_j\le x\le\delta\) for some large
\(A\), small \(\delta>0\) and all large \(j\). Otherwise an
intermediate rescaling at points of failure with \(x/k_j\to\infty\)
and \(x\to0\) contradicts (22), where the potential is \(-5/2\).
A solution of the transformed equation cannot have two zeros in
such a region by integration by parts. Choosing \(A\) large and
\(\delta\) small enough to include all the limiting zeros outside
this region, the signs at the two cuts are positive and negative,
respectively. Thus the intervening region contains exactly one
zero. All remaining zeros persist with their counts by smooth
convergence on the two closed pieces. This proves (24).


## 9. Uniqueness on the half-line

The unit-slope limits in section 7 have just **three** possible
pairs \((G,\widehat Q)\). One is \(G=1,\ \widehat Q=y+2y^2\).
Each of the two nonconstant types in (24) occurs by sections 6–8.
Here we prove uniqueness for each such type.

Write \(Q=\widehat Q\). Translate so that (6) holds, placing the
initial axis at \(x=h=(1-3\alpha)/4<0\) for fixed \(\alpha=1,2\).
The number \(C>0\) is fixed by \(\alpha\). From section 8,
\(a>0\) and \(a'=2(G-1)<0\), so \(G\) increases to 1 and
\(1-G\) is integrable at infinity. In particular \(1-G=O(1/x)\).
Also \(Q'=4x+3a\), giving \(Q=2x^2+O(x)\).
Set \(\nu=(\sqrt5-1)/2\). We claim that for some \(c>0\),
\[
 a=c x^{-\nu}(1+O(1/x)),\qquad
 Q=2x^2+\frac{3c}{1-\nu}x^{1-\nu}-\frac C3+O(x^{-\nu}). \tag{25}
\]
Indeed \(a''=2Ga/Q\). With \(z=-x a'/a>0\),
\[
 \frac{dz}{d\log x}=z^2+z-1+O(1/x).
\]
The positive solution is bounded toward infinity, since above a
fixed large bound it would blow up in finite log time. For
\(u=z-\nu\) the equation is \(du/d\log x=(z+\nu+1)u+O(1/x)\).
The coefficient is bounded below by a positive constant. Integrating
backwards from infinity gives \(u=O(1/x)\), and integration of
\((\log a)'=-z/x\) gives the first expansion. Integration of \(Q'\)
gives the second up to the constant. Substituting
\(R=4x+3a,\ 6G-4=2+3a'\) into (6) yields
\[
 C=6x^2+18xa+9a^2-3Q-\tfrac92 Qa' .
\]
Using \(a'=-za/x\), the terms of order \(x^{1-\nu}\) cancel by
\((2+\nu)(1-\nu)=1\). This fixes the constant in (25).

For two solutions of this type define
\(u_\lambda(x)=\lambda^2 Q_1(x/\lambda)-Q_2(x)\) for \(\lambda>1\)
on \(x\ge h\). For all large \(\lambda\) this is positive everywhere.
On bounded intervals this follows from \(Q_1(0)>0\). For large
\(x\ge0\), the functions \(B_i=Q_i-2x^2\) are strictly positive
on all of \([0,\infty)\) since \(B_i'=3a_i>0\). By (25) each is
bounded above and below by positive multiples of
\(1+x^{1-\nu}\). This proves uniform domination for large \(\lambda\).

Decrease \(\lambda\) from infinity. Suppose the infimum
\(\lambda_*\) of those \(\lambda>1\) for which domination holds for
all larger factors is greater than 1. By continuity
\(u_{\lambda_*}\ge0\). It is positive at \(h\). At infinity the
coefficient of \(x^{1-\nu}\) in (25) for this difference must be
strictly positive, since if zero the remaining constant term would
be \(-(\lambda_*^2-1)C/3<0\). Thus positivity persists on a common
tail for nearby factors. At an interior zero, the difference of
(12) for the two terms of \(u_{\lambda_*}\) would give
\[
 \lambda_*^2Q_1(x/\lambda_*)u_{\lambda_*}''
                  =-\tfrac23(\lambda_*^2-1)C<0,
\]
contrary to a minimum. On the remaining compact interval strict
positivity persists under small changes in the factor. This
contradicts the definition of \(\lambda_*\). Hence \(Q_1\ge Q_2\)
by taking \(\lambda\downarrow1\), and reversal proves equality.
The equation for \(Q''\) then gives equality of the two warp factors.

## 10. Finite possibilities at the degenerate end

For each integer \(m_0\ge0\) there are only **finitely many** normalized
exterior limits with a left degenerate end and \(m_0\) zeros of \(W\)
in the open interval. We prove this in the larger class of scalar
solutions of (1)–(3) with \(Q,G,L>0,\ G\le1,\ J=0\) in the interior,
the left behavior (10), and a regular analytic right end of type
\((1,1)\) in (9). The definitions in (1), including the logarithmic
derivatives, are part of these conditions. Normalize the interval
to \([0,1]\). Then \(d=(2R-2x)/3\) and \(R(1)=-1/2\).

### Compactness and normalization

This class is compact for local smooth convergence on \((0,1]\)
of \(G,Q,W\), with uniform convergence of the scaled state
\[
 \left(q,r_1,G,u,L\right)=
 \left(\frac{Q}{x^2},\frac R x,G,\frac a x,L\right)
     \longrightarrow (2,4,1,0,0) \tag{26}
\]
toward the left end, uniformly across the class. To verify this,
repeat sections 1–2. Only the right end is simple and its slope
is fixed. Uniform bounds for the integrals follow either from (1)
or by integration using the endpoint behavior. The variation and
oscillation controls only require the fixed number of interior
zeros, and hence apply here too. The left derivative remains zero,
so the limit again has exactly one degenerate end and the right
type is forced by (9). All limiting states solve the same equations.
In particular the logarithmic variables on the positive interval
are again legitimate, since the case \(L=0\) is impossible with
a degenerate end by (6). The right end remains analytic by section 3.

For uniformity in (26) rescale at any distances \(x_j\downarrow0\)
from the degenerate end. The proof of (21)–(22) for the intermediate
scales applies with initial derivative identically zero. The fixed
count still excludes any long oscillatory segment, and the sign
restriction on \(2f+b\) follows from the same equations on the
positive interval. At rescaled position 1 we obtain precisely
(26). Finally, no zeros are lost. Every \(W\) and the limit are
negative sufficiently near zero as in section 8, and the uniformly
negative Liouville potential near zero allows at most one zero there.
Choose a small fixed position where the limiting \(W\) is negative.
The approximating functions are negative there as well, so there
are no intervening zeros. Elsewhere the smooth convergence preserves
the count, including at the simple end. This proves compactness.

### Two analytic amplitudes

Use \(t=\log x\) and an overdot in this paragraph for \(d/dt\).
The state of (26) solves
\[
 \dot q=r_1-2q,\qquad \dot r_1=6G-2-r_1,\qquad \dot G=Gu/q,
 \qquad \dot u=2G-2+L-u,\qquad
 \dot L=\frac Lq\left(\frac{2r_1-2}{3}-2u\right). \tag{27}
\]
At the equilibrium (26) the five distinct eigenvalues are
\(-2,-1,-1-\nu,\nu,1\), and eigenvectors of the positive ones are
\[
 v_\nu=\left(\frac6{(1+\nu)(2+\nu)},\frac6{1+\nu},1,2\nu,0\right),
 \qquad v_1=(1/2,3/2,1/2,1,1).
\]
Writing \(X\) for deviation from the equilibrium, the local solutions
converging to it at \(-\infty\) are specified uniquely by real
amplitudes \(A,B\) with
\[
 X(t)=A e^{\nu t}v_\nu+B e^t v_1+O(e^{2\nu t}). \tag{28}
\]
The germs depend analytically on the amplitudes, which conversely
are continuous under the compactness just proved.

For details, diagonalize the linearization and write the component
equations as \(\dot X_i=\lambda_i X_i+N_i(X)\) with analytic
\(N=O(|X|^2)\). On \(t\le t_0\) with \(X\) uniformly small, integrate
the positive-eigenvalue equations backwards from \(t_0\), keeping
their data there, and the negative ones from \(-\infty\). The
bounded solution satisfies these integral equations. They contract
on a small ball both in the uniform norm and in the norm weighted
by \(e^{-\theta(t-t_0)}\), where \(1/2<\theta<\nu\).
Indeed the kernel bounds are \(1/|\lambda_i-\theta|\), or
\(1/|\lambda_i|\) without the weight, multiplied by a Lipschitz
constant tending to zero with the radius. Take the endpoint data
sufficiently small so the ball is preserved in both norms. The
weighted fixed point must coincide with the bounded one, yielding
decay \(O(e^{\theta t})\) uniformly when the data at \(t_0\) are
uniformly small. Since \(2\theta>1\), all nonlinear integrals can
now be taken from \(-\infty\), leaving the two positive homogeneous
terms. Their amplitudes are continuous by the uniformly integrable
tails after multiplication by \(e^{-\lambda_i t}\). This first
gives \(X=O(e^{\nu t})\), then (28).

Conversely prescribe bounded complex amplitudes on a neighborhood
of the desired pair. Integrating every nonlinear term from
\(-\infty\) gives a contraction on a ball in the norm weighted
by \(e^{-\nu t}\) for sufficiently negative \(t_0\). Each nonlinear
integral, before weighting, is bounded by a constant times the
squared radius times \(e^{2\nu t}/(2\nu-\lambda_i)\), and its
difference has the corresponding Lipschitz bound. This uses
\(2\nu>1\). Iteration proves analytic dependence and uniqueness
of the germs.

In (28), \(B>0\) because \(d(\log L)/dt=1+O(e^{\nu t})\)
and \(L>0\). Since \(G\le1\), this implies \(A<0\), including
exclusion of \(A=0\) by the positive order-\(e^t\) term. Rescaling
\(x\mapsto\lambda x\), \(Q\mapsto Q(\lambda x)/\lambda^2\) acts
on the amplitudes by \((A,B)\mapsto(\lambda^\nu A,\lambda B)\).
Thus choose \(A=-1\), allowing the right end to move to \(T>0\).
The single parameter
\[
                    \zeta=B(-A)^{-1/\nu}>0
\]
of the original solution determines the entire rescaled solution
and, by returning its first positive zero of \(Q\) to 1, determines
the normalized profile. Its image at fixed count is compact by
continuity and compactness above. This identification with the
parameter image is a homeomorphism.

### Discreteness by matching at the simple axis

Near any matching \(\zeta\), continue (27) from its analytic germ
to an interior point of the reference interval. Here the equations
are regular, so the data \(Q,R,G,G',Y,W\) depend analytically on
\(\zeta\). From the right end solve the jet problem of section 3
with the three variable data
\[
 T,\qquad G_y(0),\qquad G_{yy}(0)
\]
using inward distance \(y=T-x\) and the prescribed
\(Q_y(0)=T/2,\ G(0)=0\). This map to the same six interior data
has rank three. Indeed a variation with zero interior data gives
the zero variation up to the end by uniqueness of the linearized
regular equations in the interior and continuity to the end.
Differentiating \(Q(T)=0\) gives \(\delta T=0\) by the simple
slope, then both other variations vanish. Its local image is
therefore an embedded analytic submanifold by inversion of three
independent coordinates.

For clarity, the left germs (27) used here satisfy the scalar jet
equation (3). The energy defect in (1) is constant by the
logarithmic equations since \(d'=4G-2\) in (27). It vanishes at the
left endpoint by the \(O(x)\) fluxes and \(Q=O(x^2)\). Thus (3)
follows by [the zero-energy identity](MATCHING.md#1-logarithmic-variables-and-necessary-bounds).
The local matching conditions are therefore sufficient as well as
necessary. The matched scalar solution is analytic at the simple
end. Near the reference jets, \(G\) has a simple zero and \(P/G\)
has a positive finite limit there by (5) and the open jet inequality
\(1+kG_{yy}(0)/(2G_y(0))>0\). Reconstruction preserves the log
equations and \(J=0\) by analytic identity from the interior.
Positivity and \(G<1\) persist on intervening compact intervals
and near the simple end. At the degenerate end (28) fixes positivity
and \(G<1\). There too, \(W<0\) uniformly sufficiently near zero
by differentiating (28) using (27), since
\(G'''=-\nu(\nu-1)(\nu-2)x^{\nu-3}(1+o(1))\).
Thus the count persists. Conversely every nearby parameter in the
compact image uses these same right-jet neighborhoods by the
homeomorphism above and the continuous change of scale.

The compact parameter image is consequently locally the common
zero set of finitely many analytic functions of one real variable.
If it were infinite, the identity theorem at an accumulation point
would give nonempty interior. That interior would be relatively
closed in \((0,\infty)\) by the same theorem at its limit points.
It would fill the whole positive parameter axis, contradicting
compactness. This proves finiteness.

For fixed original order \(n\), every limiting exterior has at most
\(n\) zeros by persistence of simple interior zeros. Combining the
finite lists for \(0\le m_0\le n\) with section 9 therefore leaves
only finitely many pairs of unscaled and unit-slope limiting
\((G,Q)\) at which infinitely many distinct components could
accumulate. Finiteness of this list alone does not exclude multiple
components approaching an individual pair.
